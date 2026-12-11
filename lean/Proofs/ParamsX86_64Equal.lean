import X86.Effects
import Requirements.ParamsX86_64Equal
import Proofs.ParamsX86_64Concurrency
import Proofs.ParamsX86_64

namespace Libp2p.Params.X86_64

open X86
open Libp2p.VarintLength.X86_64 (applyStateWrites ambient StateEq writeN_outside)

private theorem trace_member {base : Val} {s : Cpu} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin (offsets).length, event =
      eventAt base s.regs.rsi (tableField s) (usedAddress s) (flagsAddress s) (scoringAddress s) s.regs.rdx s.regs.rsp i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  simp [path, offsets] at belongs ⊢
  omega

private theorem accesses (base : Val) (s : Cpu) (entry : Entry base s) (event)
    (member : event ∈ callTrace base s) (access : Access) (known : access ∈ event.2)
    (i : Fin access.2.2) : Protected base s (access.2.1 + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inl ⟨i, rfl⟩)
  · simp only [List.mem_singleton] at known
    subst access
    refine .inr (.inr (.inr (.inr ⟨1344 + i.val, ?_, ?_⟩)))
    · have header := entry.layout.offsetAfterHeader
      have fit := entry.layout.tableFits
      have inside : i.val < 8 := i.isLt
      unfold TopicAt.stateHeaderSize at header
      omega
    · simp [tableField, BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [List.mem_singleton] at known
    subst access
    have bound := (fieldsFit entry.layout entry.indexValid).1
    unfold usedField at bound
    have inside : i.val < 8 := i.isLt
    refine .inr (.inr (.inr (.inr ⟨TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat + i.val,
      by omega, ?_⟩)))
    have bv : tableStart s + indexValue s * 456 =
      BitVec.ofNat 64 (TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat) := TopicAt.scalarOffset _ _
    change usedAddress s + _ = _
    unfold usedAddress
    rw [bv]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [List.mem_singleton] at known
    subst access
    have bound := (fieldsFit entry.layout entry.indexValid).2.1
    unfold flagsField at bound
    have inside : i.val < 8 := i.isLt
    refine .inr (.inr (.inr (.inr ⟨TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat + 8 + i.val,
      by omega, ?_⟩)))
    have bv : tableStart s + indexValue s * 456 =
      BitVec.ofNat 64 (TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat) := TopicAt.scalarOffset _ _
    change flagsAddress s + _ = _
    unfold flagsAddress usedAddress
    rw [bv]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [List.mem_singleton] at known
    subst access
    have bound := (fieldsFit entry.layout entry.indexValid).2.2
    unfold scoringField at bound
    have inside : i.val < 8 := i.isLt
    refine .inr (.inr (.inr (.inr ⟨920 + i.val, by omega, ?_⟩)))
    change scoringAddress s + _ = _
    simp [scoringAddress, BitVec.ofNat_add, BitVec.add_assoc]
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inl ⟨i, rfl⟩))
  · simp only [List.mem_singleton] at known
    subst access
    exact .inr (.inr (.inr (.inl ⟨i, rfl⟩)))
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
    exact (peers w member).2 (eq ▸ accesses base s entry event observed _ present ⟨i, inside⟩)
  obtain ⟨serial, _, run, zero, dest, sp, running, mem, _, _, _⟩ := executes base s entry
  obtain ⟨final, scheduled, same⟩ := retires_schedule run slots size code data
  have frame := writes_frame (serial) slots.flatten
  have regs := (congrArg Cpu.regs same.1).trans frame.1
  have rip := (congrArg Cpu.rip same.1).trans frame.2.1
  have status := (congrArg Cpu.ms same.1).trans frame.2.2
  refine ⟨final, scheduled, by rw [regs, zero] <;> rfl, rip.trans dest,
    by rw [regs, sp] <;> rfl, status.trans running, ?_⟩
  intro i
  rw [same.2, writes_cell _ _ _ (fun w member eq =>
    (peers w member).2 (Or.inr (Or.inr (Or.inl ⟨i, eq.symm⟩)))), mem]

private theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step _ fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨serial, _, run, zero, _, _, _, mem, _, _, _⟩ := executes base s entry
    refine ⟨serial, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, readSize_writeSize_q]
    refine ⟨rfl, ?_⟩
    intro active
    have bounds := paramsBounds entry.layout entry.indexValid
    have size := (s.mem.readSize .q s.regs.rdi).isLt
    have small : paramsOffset (tableStart s).toNat (indexValue s).toNat < 2^64 := by
      unfold stateSize at bounds
      omega
    simpa only [resultOffset, result, if_pos active, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using bounds
  · intro base s entry
    obtain ⟨serial, _, run, _, dest, sp, running, _, regs, _, _⟩ := executes base s entry
    exact ⟨serial, run, dest, sp, running, regs⟩
  · intro base s entry
    obtain ⟨serial, _, run, _, _, _, _, mem, _, _, _⟩ := executes base s entry
    refine ⟨serial, run, ?_, accesses base s entry⟩
    intro a apart
    rw [mem, referenceMemory]
    exact writeN_outside _ _ _ _ 8 (fun i hi hit => apart ⟨⟨i, hi⟩, hit⟩)
  · intro base s entry
    obtain ⟨serial, actual, run, _, dest, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨serial, run, actual, dest, fun _ steps => runs_deterministic steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    have offset : (offsets)[i.val] ∈ offsets := List.getElem_mem i.isLt
    simpa only [eventAt, getElem!_pos (offsets) i.val i.isLt] using (entry.returnOutside _ offset).symm
  · exact concurrency
  · intro base s t es et state input index table stack _ output
    obtain ⟨sf, _, sr, _⟩ := executes base s es
    obtain ⟨tf, _, tr, _⟩ := executes base t et
    exact ⟨sf, tf, sr, tr, by simp [callTrace, tableField, usedAddress, flagsAddress, scoringAddress, input, index, table, output, stack, state]⟩
  · intro base s entry
    obtain ⟨serial, _, run, zero, _, _, _, mem, _, frame, bits⟩ := executes base s entry
    exact ⟨serial, run, mem, zero, frame, bits⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨serial, actual, run, _, _, _, _, _, _, _, _⟩ := executes base s entry
    exact ⟨serial, run, actual, rfl⟩
  · intro base s entry
    obtain ⟨serial, _, run, _, _, _, running, _, _, frame, _⟩ := executes base s entry
    exact ⟨serial, run, running, frame⟩

end Libp2p.Params.X86_64
