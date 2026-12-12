import Requirements.SeenDeliveredX86_64Equal
import Proofs.SeenDeliveredX86_64Call
import Proofs.SeenDeliveredX86_64Schedule
import X86.Effects

namespace Libp2p.SeenDelivered.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Within StateEq may_readN)

private def observeInstruction (s : Cpu) (instruction : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, instruction.len, none, some (ea.addr s next, width.bytes)⟩
  | .bin .cmp width (.mem ea) _ | .bin .cmp width _ (.mem ea) =>
    ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .movx .zero _ width _ (.mem ea) => ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .ret => ⟨s.rip, instruction.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instruction.len, none, none⟩

private theorem exactObservation (s : Cpu) (i : Fin 15) :
    observationAt s i.val = observeInstruction s instructions[i.val]! := by
  obtain ⟨i, bound⟩ := i
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observationAt, observeInstruction, instructions, sites, Ea.addr, Ea.offset, Regs.get]

private theorem deterministic {rights : Rights} {base stop : Val} {s final : Cpu}
    {events : List Observation} (run : FirstReturn rights base stop s events final)
    {other : Cpu} {trace : List Observation} (repeatRun : FirstReturn rights base stop s trace other) :
    other = final ∧ trace = events := by
  induction run generalizing other trace with
  | done s ret =>
    cases repeatRun with
    | done => exact ⟨rfl, rfl⟩
    | next _ before => exact False.elim (before ret)
  | @next s final tail i before running fetched grant execute rest ih =>
    cases repeatRun with
    | done _ ret => exact False.elim (before ret)
    | @next _ _ _ j _ _ loaded _ _ further =>
      have decoded := Option.some.inj (loaded.symm.trans fetched)
      rw [decoded] at further
      obtain ⟨eq, traceEq⟩ := ih further
      refine ⟨eq, ?_⟩
      rw [traceEq, exactObservation s j, exactObservation s i, decoded]

private theorem endsAt {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) : t.rip = stop := by
  induction run with
  | done _ ret => exact ret
  | next _ _ _ _ _ _ _ ih => exact ih

private theorem retiresBefore {rights : Rights} {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn rights base stop s events t) (e : Observation) (seen : e ∈ events) :
    e.pc ≠ stop := by
  induction run with
  | done => simp at seen
  | next _ prior _ _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact prior
    · exact ih later

private theorem fieldByte (base : Val) (off i extent : Nat) (inside : off + i < extent) :
    Libp2p.VarintPut.X86_64.Region base extent (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  ⟨off + i, inside, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem readWithin {read write : Val → Prop} {o : Observation}
    {address : Val} {width : Nat} (seen : o.read = some (address, width)) (noWrite : o.write = none)
    (allowed : ∀ j < width, read (address + BitVec.ofNat 64 j)) :
    Within read write o := by
  constructor
  · intro a n h j bound
    rw [seen] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact allowed j bound
  · intro a n h
    rw [noWrite] at h
    contradiction

set_option linter.unusedSimpArgs false

private theorem projectedWithin (base : Val) (s : Cpu) (cursor i : Nat)
    (fit : cursor + 2 ≤ 2 * capacity ∨ i ≠ 4) :
    Within (readable s) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8)
      (projected base s.regs.rdi s.regs.rdx s.regs.rsp (s.regs.rsi + BitVec.ofNat 64 cursor) i) := by
  constructor
  · intro a n h j bound
    by_cases count : i = 0
    · subst i
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .inl (fieldByte _ 8 j _ (by omega))
    by_cases key : i = 1
    · subst i
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .inl ⟨j, by omega, rfl⟩
    by_cases record : i = 4
    · subst i
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .inr (.inl (fieldByte _ cursor j _ (by omega)))
    by_cases ret : i = 14
    · subst i
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact .inr (.inr ⟨j, bound, rfl⟩)
    simp [projected, show (match i with
      | 0 => some (s.regs.rdi + 8, 8)
      | 1 => some (s.regs.rdi, 8)
      | 4 => some (s.regs.rsi + BitVec.ofNat 64 cursor, 2)
      | 14 => some (s.regs.rsp, 8)
      | _ => none) = none by split <;> simp_all] at h
  · intro a n h j bound
    simp only [projected] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact ⟨j, bound, rfl⟩
    · contradiction

private theorem scanWithin (base : Val) (s : Cpu) (cursor : Nat) (rows : List (BitVec 16))
    (fit : cursor + 2 * rows.length ≤ 2 * capacity) (o : Observation)
    (member : o ∈ projectedPath base s.regs.rdi s.regs.rdx s.regs.rsp (s.regs.rsi + BitVec.ofNat 64 cursor)
      (scanSites (s.mem.readSize .q s.regs.rdi) rows)) :
    Within (readable s) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
  induction rows generalizing cursor with
  | nil =>
    simp [scanSites, projectedPath] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact projectedWithin _ _ _ _ (.inr (by decide))
  | cons slot rest ih =>
    have bound : cursor + 2 ≤ 2 * capacity := by simp at fit; omega
    have later : cursor + 2 + 2 * rest.length ≤ 2 * capacity := by simp at fit; omega
    by_cases hit : slot.zeroExtend 64 = s.mem.readSize .q s.regs.rdi
    · simp [scanSites, hit, projectedPath] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact projectedWithin _ _ _ _ (.inl bound)
    · simp [scanSites, hit, projectedPath] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | tail
      all_goals try solve | exact projectedWithin _ _ _ _ (.inl bound)
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at tail
        exact ih (cursor + 2) later tail

private theorem callWithin {rights : Rights} {base : Val} {s : Cpu} {rows : List (BitVec 16)}
    (boundary : Boundary rights base s rows) (o : Observation) (member : o ∈ events base s rows) :
    Within (readable s) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
  simp [events, publicTrace, projectedPath] at member
  rcases member with rfl | rfl | scan
  · simpa using projectedWithin base s 0 0 (.inr (by decide))
  · simpa using projectedWithin base s 0 1 (.inr (by decide))
  · have fits := boundary.geometry.countFits
    exact scanWithin base s 0 rows (by omega) o (by simpa using scan)

private theorem traceLength (base query table output stack key : Val) (rows : List (BitVec 16)) :
    (publicTrace base query table output stack key rows).length ≤ 8 * rows.length + 11 := by
  have projectedLength (cursor : Val) (path : List Nat) :
      (projectedPath base query output stack cursor path).length = path.length := by
    induction path generalizing cursor <;> simp [projectedPath, *]
  unfold publicTrace
  rw [projectedLength]
  simp only [List.length_cons]
  induction rows with
  | nil => simp [scanSites]
  | cons slot rest ih =>
    by_cases hit : slot.zeroExtend 64 = key <;> simp [scanSites, hit] <;> omega

private theorem scanWrite (base query output stack peer table : Val) (rows : List (BitVec 16)) :
    ∃ event ∈ projectedPath base query output stack table (scanSites peer rows),
      event.write = some (output, 8) := by
  induction rows generalizing table with
  | nil =>
    exact ⟨projected base query output stack table 12, by simp [scanSites, projectedPath], rfl⟩
  | cons slot tail ih =>
    by_cases hit : slot.zeroExtend 64 = peer
    · exact ⟨projected base query output stack table 10, by simp [scanSites, hit, projectedPath], rfl⟩
    · obtain ⟨o, seen, wrote⟩ := ih (table + 2)
      refine ⟨o, ?_, wrote⟩
      simp [scanSites, hit, projectedPath]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr seen)))))))

private theorem writeFrame (s : Cpu) (writes : List Peer) :
    (applyWrites s writes).regs = s.regs ∧ (applyWrites s writes).ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons w pending ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem writeCell (s : Cpu) (writes : List Peer) (a : Val)
    (apart : ∀ w ∈ writes, a ≠ w.1) :
    (applyWrites s writes).mem.read a = s.mem.read a := by
  induction writes generalizing s with
  | nil => rfl
  | cons w pending ih =>
    change (applyWrites {s with mem := s.mem.write w.1 w.2} pending).mem.read a = _
    rw [ih _ (fun v h => apart v (List.mem_cons_of_mem _ h))]
    exact Mem.read_write_ne _ _ _ _ (apart w List.mem_cons_self)

private theorem concurrency : ConcurrencyClaim := by
  intro rights base s rows boundary slots size allowed
  obtain ⟨serial, run, _, status, _, live, _, memory⟩ := call boundary
  obtain ⟨final, scheduled, same⟩ := run.schedule slots size
    (fun w member => (allowed w member).2.1) (fun w member => (allowed w member).2.2)
  have frame := writeFrame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have stillLive := (congrArg Cpu.ms same.1).trans frame.2
  obtain ⟨event, seen, wrote⟩ := scanWrite base s.regs.rdi s.regs.rdx s.regs.rsp
    (s.mem.readSize .q s.regs.rdi) s.regs.rsi rows
  have outputEvent : event ∈ events base s rows := by
    simp only [events, publicTrace, projectedPath, if_neg (by decide : 0 ≠ 7), if_neg (by decide : 1 ≠ 7), List.mem_cons]
    exact Or.inr (Or.inr seen)
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans status, stillLive.trans live, ?_⟩
  have unchanged : final.mem.readSize .q s.regs.rdx = serial.mem.readSize .q s.regs.rdx := by
    apply may_readN
    intro i bound
    rw [same.2]
    apply writeCell
    intro w member equal
    exact ((allowed w member).2.2 _ outputEvent).2 _ _ wrote i bound equal.symm
  rw [unchanged, memory, readSize_writeSize_q]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro rights b s rows boundary
    obtain ⟨final, run, _, zero, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, zero, by rw [memory, readSize_writeSize_q]; rfl⟩
  · intro rights b s rows boundary
    obtain ⟨final, run, _, _, stack, live, ambient, _⟩ := call boundary
    exact ⟨final, run, live, endsAt run, stack, ambient⟩
  · intro rights b s rows boundary
    obtain ⟨final, run, _, _, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, fun a outside => by rw [memory]; exact patchOutside _ _ _ _ outside,
      callWithin boundary⟩
  · intro rights b s rows boundary
    obtain ⟨final, run, _, _, _, _, _, _⟩ := call boundary
    exact ⟨final, run, traceLength .., fun _ _ h => deterministic run h, retiresBefore run⟩
  · exact concurrency
  · intro rights b s t rows source target query table result stack key
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before, after, ?_⟩
    unfold events
    rw [key, query, table, result, stack]
  · intro rights b s rows boundary
    obtain ⟨final, run, _, status, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro rights b s rows boundary
    obtain ⟨final, run, _⟩ := call boundary
    exact ⟨final, run, traceLength ..⟩
  · intro rights b s rows boundary
    obtain ⟨final, run, _, _, _, live, ambient, memory⟩ := call boundary
    exact ⟨final, run, live, ambient, memory⟩

end Libp2p.SeenDelivered.X86_64
