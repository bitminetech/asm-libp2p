import Requirements.WakeAtARM64Equal
import Proofs.WakeAtARM64Concurrency

namespace Libp2p.WakeAt.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {base s event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin 7, event =
      eventAt base (s.readReg64 .x1) (s.readReg64 .x0) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  by_cases early : proposed s < current s <;> simp [path, early] at belongs <;> omega

private theorem accesses (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width))
    (i : Fin width) : InWord (p + BitVec.ofNat 64 i.val) (s.readReg64 .x0) ∨
      InWord (p + BitVec.ofNat 64 i.val) (s.readReg64 .x1) := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr ⟨i, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨i, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl ⟨i, rfl⟩
  · contradiction

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  unfold referenceMemory
  split <;> simp only [Memory.write64, write8_perm]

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
    obtain ⟨_, run, zero, _, _, _, _, mem, _, _⟩ := refinement base s entry
    refine ⟨finalState base s, run, zero, mem, ?_⟩
    rw [mem, referenceMemory]
    split <;> rename_i early
    · rw [read64_after_write64]
    · rw [deadline_eq, if_neg early]; rfl
  · intro base s entry
    obtain ⟨_, run, _, pc, sp, live, _, _, _, regs⟩ := refinement base s entry
    exact ⟨finalState base s, run, pc, sp, live, regs⟩
  · intro base s entry
    obtain ⟨_, run, _, _, _, _, _, mem, _, _⟩ := refinement base s entry
    refine ⟨finalState base s, run, ?_, ?_, accesses base s⟩
    · intro a outside
      rw [mem, referenceMemory]
      split
      · exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ (fun i hit => outside ⟨i, hit⟩)
      · rfl
    · intro a
      rw [mem, retains_permissions]
  · intro base s entry
    obtain ⟨actual, run, _, pc, _, _, _, _, _, _⟩ := refinement base s entry
    refine ⟨finalState base s, run, actual, pc, fun _ steps => steps_deterministic base steps actual, ?_⟩
    intro event member
    obtain ⟨i, rfl⟩ := trace_member member
    exact (entry.returnOutside i).symm

  · intro base s entry slots size peers
    have code (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      let byte : Fin 28 := ⟨4 * i.val + j.val, by omega⟩
      apply (peers w member).2
      left
      exact ⟨byte, by simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : BitVec 64) (n : Nat) (present : event.2 = some (p, n)) (i : Fin n) :
        p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      rcases hit ▸ accesses base s event observed p n present i with h | h
      · exact (peers w member).2 (.inr (.inr h))
      · exact (peers w member).2 (.inr (.inl h))
    obtain ⟨_, run, _, _, _, _, _, mem, _, _⟩ := refinement base s entry
    refine ⟨finalState base s, run, mem, retires_schedule run slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit => (peers w member).2 (.inr (.inr ⟨i, hit.symm⟩))), mem]
  · intro base s t es et output input _ old fresh
    exact ⟨finalState base s, finalState base t, (refinement base s es).2.1,
      (refinement base t et).2.1, by simp [callTrace, path, old, fresh, input, output]⟩
  · intro base s entry
    obtain ⟨_, run, zero, _, _, _, _, mem, frame, _⟩ := refinement base s entry
    exact ⟨finalState base s, run, mem, zero, frame⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    obtain ⟨steps, run, _, _, _, _, _, _, _, _⟩ := refinement base s entry
    exact ⟨finalState base s, run, steps, by by_cases early : proposed s < current s <;>
      simp [callTrace, path, early]⟩
  · intro base s entry
    obtain ⟨_, run, _, _, _, _, trace, _, frame, _⟩ := refinement base s entry
    exact ⟨finalState base s, run, trace, frame⟩

end Libp2p.WakeAt.ARM64
