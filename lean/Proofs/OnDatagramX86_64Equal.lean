import Proofs.OnDatagramX86_64Call
import Requirements.OnDatagramX86_64Equal
import Proofs.OnDatagramX86_64Schedule
import X86.Effects

namespace Libp2p.OnDatagram.X86_64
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

private theorem writeWithin {s : Cpu} {q : Request} {o : Observation} {address : Val}
    (v : Valid q) (ok : Fits q) (out : Target s.regs.rdi q address)
    (seen : o.write = some (address, 8)) (noRead : o.read = none) :
    Within (readable s q) (Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent) o := by
  refine ⟨by simp [noRead], ?_⟩
  intro a n h j bound
  rw [seen] at h
  obtain ⟨rfl,rfl⟩ := Option.some.inj h
  exact target_inside v ok out ⟨j,bound,rfl⟩

private theorem callWithin {rights : Rights} {base : Val} {s : Cpu} {q : Request}
    (boundary : Boundary rights base s q) (o : Observation) (member : o ∈ events base s q) :
    Within (readable s q) (Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent) o := by
  have cap : 24 ≤ q.extent := by
    have a := boundary.valid.header
    have b := boundary.valid.within
    unfold Request.cursor at b
    omega
  have ret (pc : Val) : Within (readable s q) (Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent)
      ⟨pc,1,some (s.regs.rsp,8),none⟩ :=
    readWithin rfl rfl (fun i fit => .inr (.inr ⟨i, fit, rfl⟩))
  unfold events publicTrace at member
  rcases List.mem_append.mp member with setup | tail
  · simp [checkTrace] at setup
    rcases setup with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact readWithin rfl rfl (fun i fit => .inl ⟨i,by omega,rfl⟩)
    · exact readWithin rfl rfl (fun i fit => .inl (fieldByte _ 8 i _ (by omega)))
    · exact readWithin rfl rfl (fun i fit => .inl (fieldByte _ 16 i _ (by omega)))
    · exact readWithin rfl rfl (fun i fit => .inr (.inl ⟨i, by unfold Request.length; omega, rfl⟩))
    all_goals exact plainWithin _ _ _
  split at tail
  next ok =>
    rcases List.mem_append.mp tail with header|loop
    · simp [headerTrace] at header
      rcases header with rfl|rfl|rfl|rfl|rfl|rfl
      · exact plainWithin _ _ _
      · exact plainWithin _ _ _
      · exact writeWithin boundary.valid ok .count rfl rfl
      · exact writeWithin boundary.valid ok .size rfl rfl
      · exact writeWithin boundary.valid ok .kind rfl rfl
      · exact plainWithin _ _ _
    have body (i n : Nat) (left : i+n=q.words)
        (seen : o ∈ loopTrace base s.regs.rsi (dest s.regs.rdi q) s.regs.rsp i n) :
        Within (readable s q) (Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent) o := by
      induction n generalizing i with
      | zero =>
        simp [loopTrace] at seen
        rcases seen with rfl|rfl|rfl|rfl <;> first | exact plainWithin _ _ _ | exact ret _
      | succ n ih =>
        rcases List.mem_append.mp seen with now|later
        · simp at now
          rcases now with rfl|rfl|rfl|rfl|rfl|rfl <;> try exact plainWithin _ _ _
          · exact readWithin rfl rfl (fun j fit => .inr (.inl
              (fieldByte _ (16 + i * 8) j _ (by have := body_inside (by omega : i < q.words); omega))))
          · exact writeWithin boundary.valid ok (.body i (by omega)) rfl rfl
        · exact ih (i+1) (by omega) later
    exact body 0 _ (Nat.zero_add _) loop
  next =>
    simp at tail
    rcases tail with rfl|rfl
    · exact plainWithin _ _ _
    · exact ret _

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
  intro rights base s q boundary slots size allowed
  obtain ⟨serial, run, _, status, live, _, _, memory⟩ := call boundary
  obtain ⟨final, scheduled, same⟩ := run.schedule slots size
    (fun w member => (allowed w member).2.1) (fun w member => (allowed w member).2.2.2)
  have frame := writeFrame serial slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have stillLive := (congrArg Cpu.ms same.1).trans frame.2
  refine ⟨final, scheduled, (congrArg Regs.rax regs).trans status, stillLive.trans live, ?_⟩
  intro p inside
  rw [same.2, ← memory]
  apply writeCell
  intro w member equal
  exact (allowed w member).2.2.1 (equal ▸ inside)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro rights b s q boundary
    obtain ⟨final, run, _, zero, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, zero, memory, capacity boundary.valid⟩
  · intro rights b s q boundary
    obtain ⟨final, run, _, _, live, stack, ambient, _⟩ := call boundary
    exact ⟨final, run, live, endsAt run, stack, ambient⟩
  · intro rights b s q boundary
    obtain ⟨final, run, _, _, _, _, _, memory⟩ := call boundary
    refine ⟨final, run, ?_, callWithin boundary⟩
    intro a outside
    rw [memory, expected]
    apply append_invariant (m := s.mem) (P := fun m : Mem => m.read a = s.mem.read a) rfl
    intro m p v prev ok target
    exact (patchOutside m p v a (fun hit => outside (target_inside boundary.valid ok target hit))).trans prev
  · intro rights b s q boundary
    obtain ⟨final, run, bound, _, _, _, _, _⟩ := call boundary
    exact ⟨final, run, bound, fun _ _ h => deterministic run h, retiresBefore run⟩
  · exact concurrency
  · intro rights b s t q r source target layout state query stack
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before, after, ?_⟩
    obtain ⟨e,o,c,w⟩ := layout
    simp only [events,publicTrace,dest,Fits,Request.length,Request.cursor,Request.room,state,query,stack,e,o,c,w]
  · intro rights b s q boundary
    obtain ⟨final, run, _, status, _, _, _, memory⟩ := call boundary
    exact ⟨final, run, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro rights b s q boundary
    obtain ⟨final, run, bound, _⟩ := call boundary
    exact ⟨final, run, bound⟩
  · intro rights b s q boundary
    obtain ⟨final, run, _, _, live, _, ambient, memory⟩ := call boundary
    exact ⟨final, run, live, ambient, memory⟩

end Libp2p.OnDatagram.X86_64
