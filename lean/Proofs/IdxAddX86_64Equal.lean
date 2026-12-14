import Proofs.IdxAddX86_64Call
import Requirements.IdxAddX86_64Equal
import Proofs.IdxAddX86_64Schedule
import X86.Effects

namespace Libp2p.IdxAdd.X86_64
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

private theorem exactObservation (s : Cpu) (i : Fin 25) :
    observationAt s i.val = observeInstruction s instructions[i.val]! := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem plainWithin {read write : Val → Prop} (b : Val) (off len : Nat) :
    Within read write (plain b off len) := by simp [Within, plain]

private theorem roundsWithin {read write : Val → Prop} (b : Val) (n : Nat) :
    ∀ o ∈ roundsTrace b n, Within read write o := by
  induction n with
  | zero => simp [roundsTrace]
  | succ n ih =>
    intro o h
    rw [roundsTrace] at h
    rcases List.mem_append.mp h with first | rest
    · simp only [roundTrace, List.mem_cons, List.not_mem_nil, or_false] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact plainWithin _ _ _
    · exact ih o rest

private theorem probeWithin {q : Request} {cells : Cells} {path : List Nat} {i found : Nat}
    {write : Val → Prop} (s : Cpu) (b : Val) (h : Search q.slots cells i path found) :
    ∀ o ∈ probeTrace b s.regs.rdi q.slots path, Within (readable s (q.slots*4)) write o := by
  have check (j : Nat) (bound : j < q.slots) (o : Observation)
      (seen : o ∈ checkTrace b s.regs.rdi j) : Within (readable s (q.slots*4)) write o := by
    simp only [checkTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · apply readWithin rfl rfl
      intro k inside
      left
      have addr : slot s.regs.rdi j = s.regs.rdi + BitVec.ofNat 64 (j*4) := by
        rw [slot, BitVec.ofNat_mul]
      rw [addr]
      exact fieldByte _ _ _ _ (by omega)
    · exact plainWithin _ _ _
  induction h with
  | @vacant i bound empty =>
    simpa only [probeTrace, if_true, List.append_nil] using check i bound
  | @occupied i rest found bound busy tail ih =>
    have ne : rest ≠ [] := by cases tail <;> simp
    intro o seen
    rw [probeTrace, if_neg ne] at seen
    rcases List.mem_append.mp seen with first | later
    · exact check i bound o first
    rcases List.mem_append.mp later with next | last
    · unfold nextTrace at next
      split at next <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at next
      · rcases next with rfl | rfl | rfl <;> exact plainWithin _ _ _
      · rcases next with rfl | rfl | rfl | rfl | rfl <;> exact plainWithin _ _ _
    · exact ih o last

private theorem callWithin {rights : Rights} {base : Val} {s : Cpu} {q : Request} {cells : Cells}
    (boundary : Boundary rights base s q cells) (o : Observation) (member : o ∈ events base s q cells) :
    Within (readable s (q.slots*4)) (Libp2p.VarintPut.X86_64.Region (output s q cells) 4) o := by
  unfold events publicTrace at member
  rcases List.mem_append.mp member with setup | tail
  · simp only [setupTrace, List.mem_cons, List.not_mem_nil, or_false] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl
    · exact readWithin rfl rfl (fun i fit => .inr (.inl (fieldByte _ 16 i _ (by omega))))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl (fieldByte _ 8 i _ (by omega))))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl ⟨i, by omega, rfl⟩))
    · exact plainWithin _ _ _
    · exact plainWithin _ _ _
  rcases List.mem_append.mp tail with rounds | rest
  · exact roundsWithin _ _ _ rounds
  rcases List.mem_append.mp rest with inc | remaining
  · rw [List.mem_singleton.mp inc]
    exact plainWithin _ _ _
  rcases List.mem_append.mp remaining with scan | exit
  · exact probeWithin (q := q) s base boundary.valid.search o scan
  · simp only [exitTrace, List.mem_cons, List.not_mem_nil, or_false] at exit
    rcases exit with rfl | rfl | rfl
    · constructor
      · intro a n h
        contradiction
      · intro a n h i bound
        obtain ⟨rfl,rfl⟩ := Option.some.inj h
        exact ⟨i, bound, rfl⟩
    · exact plainWithin _ _ _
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
  intro rights base s q cells boundary slots size allowed
  obtain ⟨serial, run, _, status, live, _, _, memory⟩ := call boundary
  obtain ⟨final, scheduled, same⟩ := run.schedule slots size
    (fun w member => (allowed w member).2.1) (fun w member => (allowed w member).2.2)
  have frame := writeFrame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have stillLive := (congrArg Cpu.ms same.1).trans frame.2
  have outputEvent : (⟨base+68#64,4,none,some (output s q cells,4)⟩ : Observation) ∈ events base s q cells := by
    unfold events publicTrace
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ List.mem_cons_self)))
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans status, stillLive.trans live, ?_⟩
  intro i bound
  dsimp only
  rw [same.2, ← memory]
  apply writeCell
  intro w member equal
  exact ((allowed w member).2.2 _ outputEvent).2 _ _ rfl i bound equal.symm

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro rights b s q cells boundary
    obtain ⟨final, run, _, zero, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, zero, memory⟩
  · intro rights b s q cells boundary
    obtain ⟨final, run, _, _, live, stack, ambient, _⟩ := call boundary
    exact ⟨final, run, live, endsAt run, stack, ambient⟩
  · intro rights b s q cells boundary
    obtain ⟨final, run, _, _, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, fun a outside => by rw [memory, expected_eq]; exact patchOutside _ _ _ _ outside,
      callWithin boundary⟩
  · intro rights b s q cells boundary
    obtain ⟨final, run, bound, _, _, _, _, _⟩ := call boundary
    exact ⟨final, run, bound, fun _ _ h => deterministic run h, retiresBefore run⟩
  · exact concurrency
  · intro rights b s t q cells source target state query stack
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before, after, ?_⟩
    unfold events
    rw [state, query, stack]
  · intro rights b s q cells boundary
    obtain ⟨final, run, _, status, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro rights b s q cells boundary
    obtain ⟨final, run, bound, _⟩ := call boundary
    exact ⟨final, run, bound⟩
  · intro rights b s q cells boundary
    obtain ⟨final, run, _, _, live, _, ambient, memory⟩ := call boundary
    exact ⟨final, run, live, ambient, memory⟩

end Libp2p.IdxAdd.X86_64
