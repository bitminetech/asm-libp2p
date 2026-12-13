import X86.Effects
import Requirements.GsProposalX86_64Equal
import Proofs.GsProposalX86_64Serial
import Proofs.GsProposalX86_64Concurrency

namespace Libp2p.GsProposal.X86_64

open X86
open Libp2p.VarintLength.X86_64 (ambient applyStateWrites StateEq writeN_outside may_readN)

private theorem subrange {a base : Val} {n width offset : Nat} (inside : offset + width ≤ n)
    (member : InBytes a (base + BitVec.ofNat 64 offset) width) : InBytes a base n := by
  obtain ⟨i, eq⟩ := member
  refine ⟨⟨offset + i.val, by have h := i.isLt; omega⟩, ?_⟩
  rw [eq, BitVec.add_assoc, BitVec.ofNat_add]

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 13, event = eventAt base s i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  exact ⟨⟨i, List.mem_range.mp belongs⟩, equal.symm⟩

private theorem accesses (base : Val) (s : Cpu) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : AllowedAccess base s (access.2.1 + BitVec.ofNat 64 i.val) access.1 := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  have last : 16 * row (chosen s) ≤ 32 := by have h := row_bound (chosen s); omega
  split at known
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact .inl (subrange (width := 8) (offset := 640) (by decide) ⟨i, rfl⟩)
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact .inl (subrange (width := 8) (offset := 688) (by decide) ⟨i, rfl⟩)
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨i, rfl⟩)
  next =>
    simp only [List.mem_singleton] at known
    subst access
    refine .inr (.inr (.inl (subrange (width := 8) (offset := 56 + 16 * row (chosen s)) (by unfold codeAndTable; omega) ?_)))
    refine ⟨i, ?_⟩
    simp only [literal, literalOffset, BitVec.ofNat_add, BitVec.add_assoc]
  next =>
    simp only [List.mem_singleton] at known
    subst access
    refine .inr (.inr (.inl (subrange (width := 8) (offset := 56 + 16 * row (chosen s) + 8) (by unfold codeAndTable; omega) ?_)))
    refine ⟨i, ?_⟩
    simp only [literal, literalOffset, BitVec.ofNat_add, BitVec.add_assoc]
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact ⟨⟨i.val, by have h : i.val < 8 := i.isLt; unfold outputBytes; omega⟩, rfl⟩
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact subrange (width := 8) (offset := 8) (by decide) ⟨i, rfl⟩
  next =>
    simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr ⟨i, rfl⟩))
  next => simp at known

private theorem allowed_protected {base : Val} {s : Cpu} {address : Val} {writing : Bool}
    (allowed : AllowedAccess base s address writing) : Protected base s address := by
  cases writing
  · rcases allowed with configPart | inputPart | codePart | stackPart
    · exact .inr (.inl configPart)
    · exact .inr (.inr (.inl inputPart))
    · exact .inl codePart
    · exact .inr (.inr (.inr (.inr stackPart)))
  · exact .inr (.inr (.inr (.inl allowed)))

private theorem peer_frame (s : Cpu) (writes : List (Val × BitVec 8)) (address : Val)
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
  have code (w) (member : w ∈ slots.flatten) (i : Nat) (inside : i < image.length) :
      base + BitVec.ofNat 64 i ≠ w.1 :=
    fun eq => (peers w member).2 (Or.inl ⟨⟨i, Nat.lt_trans inside (by decide +kernel)⟩, eq.symm⟩)
  have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
      (write : Bool) (p : Val) (n : Nat) (present : (write,p,n) ∈ event.2)
      (i : Nat) (inside : i < n) : p + BitVec.ofNat 64 i ≠ w.1 := by
    intro eq
    exact (peers w member).2 (eq ▸ allowed_protected (accesses base s event observed _ present ⟨i, inside⟩))
  obtain ⟨final, scheduled, same⟩ := retires_schedule (retires base s entry) slots size code data
  refine ⟨state13 s, final, retires base s entry, finalMemory base s entry, scheduled, same.1, same.2, ?_⟩
  intro i
  dsimp only
  rw [same.2, peer_frame _ _ _ (fun w member eq =>
    (peers w member).2 (.inr (.inr (.inr (.inl ⟨i, eq.symm⟩))))), finalMemory base s entry]

private theorem reference_words (s : Cpu) :
    (referenceMemory s).readSize .q (output s) = (result s).1 ∧
      (referenceMemory s).readSize .q (output s + 8) = (result s).2 := by
  let m := s.mem.writeSize .q (output s) (result s).1
  constructor
  · have same : (referenceMemory s).readSize .q (output s) = m.readSize .q (output s) := by
      apply may_readN
      intro i hi
      apply writeN_outside
      intro j hj equal
      change i < 8 at hi
      change j < 8 at hj
      have shifted : output s + BitVec.ofNat 64 i = output s + (8 + BitVec.ofNat 64 j) := by
        simpa only [BitVec.add_assoc] using equal
      rw [BitVec.add_comm (output s) (BitVec.ofNat 64 i),
        BitVec.add_comm (output s) (8 + BitVec.ofNat 64 j)] at shifted
      have impossible := congrArg (fun x => x - output s) shifted
      simp only [BitVec.add_sub_cancel] at impossible
      have hn := congrArg BitVec.toNat impossible
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega),
        Nat.mod_eq_of_lt (show 8 + j < 2^64 by omega)] at hn
      omega
    rw [same]
    exact readSize_writeSize_q _ _ _
  · exact readSize_writeSize_q _ _ _

set_option maxHeartbeats 1600000 in
private theorem preserved_registers (s : Cpu) (r : GPR)
    (outside : r ∉ ([.rax, .rcx, .r8, .r9, .rsp] : List GPR)) :
    (state13 s).regs.get r = s.regs.get r := by
  cases r <;> simp at outside <;> rfl

set_option maxHeartbeats 2500000 in
private theorem ambient_frame (s : Cpu) : ambient (state13 s) = ambient s := rfl
set_option maxHeartbeats 1500000 in
private theorem oracle_frame (s : Cpu) : (state13 s).oracle.bits = s.oracle.bits := rfl

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    refine ⟨state13 s, retires base s entry, statusZero s, finalMemory base s entry, ?_⟩
    rw [finalMemory base s entry]
    exact reference_words s
  · intro base s entry
    refine ⟨state13 s, retires base s entry, finalPC base s entry, finalStack s,
      (finalRunning s).trans entry.running, preserved_registers s⟩
  · intro base s entry
    refine ⟨state13 s, retires base s entry, ?_, accesses base s⟩
    rw [finalMemory base s entry]
    exact preserve_frame s
  · intro base s entry
    have run : Runs base 13 s (state13 s) := (retires base s entry).runs
    refine ⟨state13 s, retires base s entry, run, finalPC base s entry,
      fun _ steps => runs_deterministic steps run, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : (offsets)[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos offsets i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et cfg idx out stack bit12 bit13 selectedIdx
    have same : chosen s = chosen t := by simp [chosen, bit12, bit13, selectedIdx]
    refine ⟨state13 s, state13 t, retires base s es, retires base t et, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro i _
    unfold eventAt
    split <;> simp only [cfg, idx, out, stack, same]
  · intro base s entry
    exact ⟨state13 s, retires base s entry, finalMemory base s entry,
      statusZero s, ambient_frame s, oracle_frame s⟩
  · exact ⟨by decide +kernel, fun base s entry =>
      ⟨state13 s, retires base s entry, (retires base s entry).runs⟩⟩
  · intro base s entry
    exact ⟨state13 s, retires base s entry, (finalRunning s).trans entry.running, ambient_frame s⟩

#print axioms equal

end Libp2p.GsProposal.X86_64
