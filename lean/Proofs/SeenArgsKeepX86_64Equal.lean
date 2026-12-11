import X86.Effects
import Requirements.SeenArgsKeepX86_64Equal
import Proofs.SeenArgsKeepX86_64Concurrency
import Proofs.SeenArgsKeepReference

namespace Libp2p.SeenArgsKeep.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin (offsets).length, event =
      eventAt base s.regs.rdi s.regs.rsi s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  simp_all [path, offsets]
  omega

private theorem accesses (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨⟨8 + i.val, by have hi : i.val < 8 := i.isLt; omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩)
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨⟨i.val, by have hi : i.val < 8 := i.isLt; omega⟩, rfl⟩)
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inl ⟨⟨i.val, by have hi : i.val < 8 := i.isLt; omega⟩, rfl⟩))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inl ⟨⟨8 + i.val, by have hi : i.val < 8 := i.isLt; omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr ⟨i, rfl⟩))
  · simp at known

private theorem writes_frame (s : Cpu) (writes : List (Val × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.rip = s.rip ∧ final.ms = s.ms := by
  induction writes generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w rest ih => exact ih {s with mem := s.mem.write w.1 w.2}

private theorem writes_cell (s : Cpu) (writes : List (Val × BitVec 8)) (address : Val)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.read address = s.mem.read address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites {s with mem := s.mem.write w.1 w.2} rest).mem.read address = _
    rw [ih _ (fun w member => separate w (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (separate w List.mem_cons_self)

private theorem concurrency : ConcurrencyClaim := by
  intro base s entry slots size peers
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < (image).length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, inside⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ accesses base s event observed _ present ⟨i, inside⟩)
  obtain ⟨zero, mem, dest, sp, running, _, _, _⟩ := refinement base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule (observed_steps base s entry) slots size code data
  have frame := writes_frame (finalState s) slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, zero] <;> rfl, rip.trans dest,
    by rw [regs, sp] <;> rfl, status.trans running, ?_⟩
  intro i
  rw [same.2, writes_cell _ _ _ (fun w member eq =>
    (peers w member).2 (Or.inr (Or.inr (Or.inl ⟨i, eq.symm⟩)))), mem]

set_option maxHeartbeats 700000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, _, _⟩ := refinement base s entry
    refine ⟨finalState s, observed_steps base s entry, zero, mem, ?_, ?_, ?_⟩
    · rw [mem, referenceMemory]
      have preserve : ((offsetMemory s).writeSize .q (s.regs.rsi + 8)
          (reference (header s)).slots).readSize .q s.regs.rsi = (offsetMemory s).readSize .q s.regs.rsi := by
        apply Libp2p.VarintLength.X86_64.may_readN
        intro i hi
        rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
        intro j hj bad
        rw [BitVec.add_assoc, BitVec.add_right_inj] at bad
        change BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 j at bad
        rw [← BitVec.ofNat_add (n := 64) (x := 8) (y := j)] at bad
        change i < 8 at hi
        have same := congrArg BitVec.toNat bad
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
          Nat.mod_eq_of_lt (show 8 + j < 2^64 by omega)] at same
        omega
      rw [preserve, offsetMemory, readSize_writeSize_q]
    · rw [mem, referenceMemory, readSize_writeSize_q]
    · intro extent valid
      exact (index_bounds _ _ valid).2.2.2.2.2
  · intro base s entry
    obtain ⟨_, _, dest, sp, running, regs, _, _⟩ := refinement base s entry
    exact ⟨finalState s, observed_steps base s entry, dest, sp, running, regs⟩
  · intro base s entry
    refine ⟨finalState s, observed_steps base s entry, ?_, accesses base s⟩
    intro a apart
    rw [(refinement base s entry).2.1]
    have low := outside s s.mem a (reference (header s)).indexOffset 0 apart
    have high := outside s (offsetMemory s) a (reference (header s)).slots 1 apart
    simpa [referenceMemory, offsetMemory] using high.trans (by simpa using low)
  · intro base s entry
    have run := actual_steps base s entry
    refine ⟨finalState s, observed_steps base s entry, run, ?_,
      (refinement base s entry).2.2.1, fun _ steps => runs_deterministic steps run, ?_⟩
    · rfl
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      have offset : (offsets)[i.val] ∈ offsets := List.getElem_mem i.isLt
      simpa only [eventAt, getElem!_pos (offsets) i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et input output stack _
    refine ⟨finalState s, finalState t, observed_steps base s es, observed_steps base t et, ?_⟩
    unfold callTrace
    rw [input, output, stack]
  · intro base s entry
    obtain ⟨zero, mem, _, _, _, _, frame, bits⟩ := refinement base s entry
    exact ⟨finalState s, observed_steps base s entry, mem, zero, frame, bits⟩
  · refine ⟨?_, fun base s entry =>
      ⟨finalState s, observed_steps base s entry, actual_steps base s entry⟩⟩
    decide +kernel
  · intro base s entry
    obtain ⟨_, _, _, _, running, _, frame, _⟩ := refinement base s entry
    exact ⟨finalState s, observed_steps base s entry, running, frame⟩

end Libp2p.SeenArgsKeep.X86_64
