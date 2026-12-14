import Proofs.IpCountX86_64Call
import Requirements.IpCountX86_64Equal
import Proofs.IpCountX86_64Schedule
import X86.Effects

namespace Libp2p.IpCount.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Observation Within StateEq may_readN)

private def observeInstruction (s : Cpu) (instruction : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  match instruction.op with
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, instruction.len, none, some (ea.addr s next, width.bytes)⟩
  | .bin .cmp width (.mem ea) _ | .bin .cmp width _ (.mem ea) =>
    ⟨s.rip, instruction.len, some (ea.addr s next, width.bytes), none⟩
  | .ret => ⟨s.rip, instruction.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instruction.len, none, none⟩

private theorem exactObservation (s : Cpu) (i : Fin 23) :
    observationAt s i.val = observeInstruction s instructions[i.val]! := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observationAt, observeInstruction, instructions, sites, Ea.addr, Ea.offset, Regs.get, Scale.toVal]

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

private theorem middleWithin (base : Val) (s : Cpu) (extent cursor : Nat) (i : Nat)
    (fit : cursor + 120 ≤ extent) :
    Within (readable s extent) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8)
      (middleEvent base s.regs.rdi (BitVec.ofNat 64 cursor) i) := by
  constructor
  · intro a n address j inside
    simp only [middleEvent] at address
    split at address
    · obtain ⟨rfl,rfl⟩ := Option.some.inj address
      exact .inl ⟨cursor + 4 + j, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
    · split at address
      · obtain ⟨rfl,rfl⟩ := Option.some.inj address
        exact .inl ⟨cursor + 96 + j, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
      · split at address
        · obtain ⟨rfl,rfl⟩ := Option.some.inj address
          exact .inl ⟨cursor + 104 + j, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
        · split at address
          · obtain ⟨rfl,rfl⟩ := Option.some.inj address
            exact .inl ⟨cursor + 112 + j, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
          · contradiction
  · intro a n address
    contradiction

private theorem scanWithin (base : Val) (s : Cpu) (extent cursor : Nat) (rows : List Entry)
    (fit : cursor + rows.length * stride ≤ extent) (o : Observation)
    (member : o ∈ scanTrace base s.regs.rdi (readKey s) cursor rows) :
    Within (readable s extent) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
  induction rows generalizing cursor with
  | nil =>
    simp only [scanTrace, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> simp [middleEvent, Within]
  | cons row rest ih =>
    have covers : cursor + 120 ≤ extent := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, stride] at fit
      change cursor + (rest.length * 184 + 184) ≤ extent at fit
      omega
    have next : cursor + stride + rest.length * stride ≤ extent := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at fit
      omega
    have head {sites : List Nat} (seen : o ∈ sites.map (middleEvent base s.regs.rdi (BitVec.ofNat 64 cursor))) :
        Within (readable s extent) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp seen
      exact middleWithin base s extent cursor i covers
    have tail (seen : o ∈ scanTrace base s.regs.rdi (readKey s) (cursor+stride) rest) :=
      ih (cursor + stride) next seen
    exact (List.mem_append.mp member).elim head tail

set_option linter.unusedSimpArgs false in
private theorem callWithin {rights : Rights} {base : Val} {s : Cpu}
    {extent table : Nat} {rows : List Entry}
    (boundary : Boundary rights base s extent table rows) (o : Observation)
    (member : o ∈ events base s table rows) :
    Within (readable s extent) (Libp2p.VarintPut.X86_64.Region s.regs.rdx 8) o := by
  have header : 2008 ≤ extent := by
    have first := boundary.geometry.headerFits
    have tableFit := boundary.geometry.tableFits
    exact Nat.le_trans first (Nat.le_trans (Nat.le_add_right _ _) tableFit)
  unfold events publicTrace at member
  rcases List.mem_append.mp member with setup | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl | rfl
    · exact readWithin rfl rfl (fun i fit => .inl (fieldByte _ 1328 i _ (by omega)))
    · exact readWithin rfl rfl (fun i fit => .inl (fieldByte _ 1336 i _ (by omega)))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl ⟨i, by omega, rfl⟩))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl (fieldByte _ 8 i _ (by omega))))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl (fieldByte _ 16 i _ (by omega))))
    · simp [Within]
  · rcases List.mem_append.mp tail with scan | exit
    · exact scanWithin base s extent table rows boundary.geometry.tableFits o scan
    · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with rfl | rfl | rfl
      · constructor
        · intro a n h
          contradiction
        · intro a n h i bound
          obtain ⟨rfl,rfl⟩ := Option.some.inj h
          exact ⟨i, bound, rfl⟩
      · simp [Within]
      · exact readWithin rfl rfl (fun i fit => .inr (.inr ⟨i, fit, rfl⟩))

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
  intro rights base s extent table rows boundary slots size allowed
  obtain ⟨serial, run, _, status, live, _, _, memory⟩ := call boundary
  obtain ⟨final, scheduled, same⟩ := run.schedule slots size
    (fun w member => (allowed w member).2.1) (fun w member => (allowed w member).2.2)
  have frame := writeFrame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have stillLive := (congrArg Cpu.ms same.1).trans frame.2
  have outputEvent : (⟨base+75#64,3,none,some (s.regs.rdx,8)⟩ : Observation) ∈ events base s table rows := by
    simp [events, publicTrace, exitTrace]
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans status, stillLive.trans live, ?_⟩
  have unchanged : final.mem.readSize .q s.regs.rdx = serial.mem.readSize .q s.regs.rdx := by
    apply may_readN
    intro i bound
    rw [same.2]
    apply writeCell
    intro w member equal
    exact ((allowed w member).2.2 _ outputEvent).2 _ _ rfl i bound equal.symm
  rw [unchanged, memory, readSize_writeSize_q]
  rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, _, zero, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, zero, by rw [memory, readSize_writeSize_q]; rfl⟩
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, _, _, live, stack, ambient, _⟩ := call boundary
    exact ⟨final, run, live, endsAt run, stack, ambient⟩
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, _, _, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, fun a outside => by rw [memory]; exact patchOutside _ _ _ _ outside,
      callWithin boundary⟩
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, bound, _, _, _, _, _⟩ := call boundary
    exact ⟨final, run, bound, fun _ _ h => deterministic run h, retiresBefore run⟩
  · exact concurrency
  · intro rights b s t extent table rows source target state query result stack key
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before, after, ?_⟩
    unfold events
    rw [key, state, query, result, stack]
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, _, status, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro rights b s extent table rows boundary
    obtain ⟨final, run, bound, _⟩ := call boundary
    exact ⟨final, run, bound⟩
  · intro rights b s extent table rows boundary
    obtain ⟨final, run, _, _, live, _, ambient, memory⟩ := call boundary
    exact ⟨final, run, live, ambient, memory⟩

end Libp2p.IpCount.X86_64
