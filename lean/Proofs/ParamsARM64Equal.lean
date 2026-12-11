import Requirements.ParamsARM64Equal
import Proofs.ParamsARM64Concurrency

namespace Libp2p.Params.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 18, event =
      eventAt base (s.readReg64 .x1) (tableField s) (usedAddress s) (flagsAddress s) (scoringAddress s) (s.readReg64 x2) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  simp [path] at belongs
  omega

private theorem accesses (base : BitVec 64) (s : State) (entry : Entry base s) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width))
    (i : Fin width) : InWord (p + BitVec.ofNat 64 i.val) (s.readReg64 x2) ∨
      InWord (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) ∨ InState s (p + BitVec.ofNat 64 i.val) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr (.inl ⟨i, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    apply Or.inr ∘ Or.inr
    refine ⟨1344 + i.val, ?_, by simp [tableField, BitVec.ofNat_add, BitVec.add_assoc]⟩
    have header := entry.layout.offsetAfterHeader
    have fit := entry.layout.tableFits
    have j := i.isLt
    unfold TopicAt.stateHeaderSize at header
    omega
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    apply Or.inr ∘ Or.inr
    have h := (fieldsFit entry.layout entry.indexValid).1
    unfold usedField at h
    have smaller := i.isLt
    refine ⟨TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat + i.val, by omega, ?_⟩
    have bv : tableStart s + indexValue s * 456 =
      BitVec.ofNat 64 (TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat) := TopicAt.scalarOffset _ _
    unfold usedAddress
    rw [bv]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    apply Or.inr ∘ Or.inr
    have h := (fieldsFit entry.layout entry.indexValid).2.1
    unfold flagsField at h
    have smaller := i.isLt
    refine ⟨TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat + 8 + i.val, by omega, ?_⟩
    have bv : tableStart s + indexValue s * 456 =
      BitVec.ofNat 64 (TopicAt.slotOffset (tableStart s).toNat (indexValue s).toNat) := TopicAt.scalarOffset _ _
    unfold flagsAddress usedAddress
    rw [bv]
    simp [BitVec.ofNat_add, BitVec.add_assoc]
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    apply Or.inr ∘ Or.inr
    have h := (fieldsFit entry.layout entry.indexValid).2.2
    unfold scoringField at h
    exact ⟨920 + i.val, by omega, by simp [scoringAddress, BitVec.ofNat_add, BitVec.add_assoc]⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨i, rfl⟩
  · contradiction

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  unfold referenceMemory
  simp only [Memory.write64, write8_perm]

private theorem write_cells (s : State) (writes : List (BitVec 64 × BitVec 8)) (address : BitVec 64)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun w member => separate w (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]

set_option linter.unusedSimpArgs false in
private theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
      have unique {a b c : State} (left : Step (program base) a b)
          (right : Step (program base) a c) : b = c := by
        cases left <;> cases right <;> simp_all [noHooks]
      have same := unique one other
      subst same
      exact ih tail

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨final, _, run, zero, _, _, _, _, mem, _, _⟩ := executes base s entry
    refine ⟨final, run, zero, mem, ?_⟩
    rw [mem, referenceMemory, read64_after_write64]
    refine ⟨rfl, ?_⟩
    intro active
    have bounds := paramsBounds entry.layout entry.indexValid
    have size := (s.mem.read64 (s.readReg64 .x0)).isLt
    have small : paramsOffset (tableStart s).toNat (indexValue s).toNat < 2^64 := by
      unfold stateSize at bounds
      omega
    simpa only [resultOffset, result, if_pos active, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] using bounds
  · intro base s entry
    obtain ⟨final, _, run, _, pc, sp, live, _, _, _, regs⟩ := executes base s entry
    exact ⟨final, run, pc, sp, live, regs⟩
  · intro base s entry
    obtain ⟨final, _, run, _, _, _, _, _, mem, _, _⟩ := executes base s entry
    refine ⟨final, run, ?_, ?_, accesses base s entry⟩
    · intro a outside
      rw [mem, referenceMemory]
      exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
    · intro a
      rw [mem, retains_permissions]
  · intro base s entry
    obtain ⟨final, actual, run, _, pc, _, _, _, _, _, _⟩ := executes base s entry
    refine ⟨final, run, actual, pc, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm

  · intro base s entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      let byte : Fin 72 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      rcases hit ▸ accesses base s entry event observed p n present i with h | h | h
      · exact (peers w member).2 (.inr (.inr (.inl h)))
      · exact (peers w member).2 (.inr (.inl h))
      · exact (peers w member).2 (.inr (.inr (.inr h)))
    obtain ⟨final, _, run, _, _, _, _, _, mem, _, _⟩ := executes base s entry
    refine ⟨final, run, mem, retires_schedule run slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit => (peers w member).2 (.inr (.inr (.inl ⟨i, hit.symm⟩)))), mem]
  · intro base s t es et state input index table _ output
    obtain ⟨sf, _, sr, _⟩ := executes base s es
    obtain ⟨tf, _, tr, _⟩ := executes base t et
    exact ⟨sf, tf, sr, tr, by simp [callTrace, tableField, usedAddress, flagsAddress, scoringAddress, state, input, index, table, output]⟩
  · intro base s entry
    obtain ⟨final, _, run, zero, _, _, _, _, mem, frame, _⟩ := executes base s entry
    exact ⟨final, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨final, steps, run, _, _, _, _, _, _, _, _⟩ := executes base s entry
    exact ⟨final, run, steps, rfl⟩
  · intro base s entry
    obtain ⟨final, _, run, _, _, _, _, trace, _, frame, _⟩ := executes base s entry
    exact ⟨final, run, trace, frame⟩

end Libp2p.Params.ARM64
