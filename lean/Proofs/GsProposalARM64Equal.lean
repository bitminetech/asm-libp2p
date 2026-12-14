import Requirements.GsProposalARM64Equal
import Proofs.GsProposalARM64Serial
import Proofs.GsProposalARM64Concurrency

namespace Libp2p.GsProposal.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem trace_member {base s event} (member : event ∈ callTrace base s) :
    ∃ i : Fin 14, event = eventAt base s i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  exact ⟨⟨i, List.mem_range.mp belongs⟩, eq.symm⟩

private theorem literal_inside (base : Addr) (v : Version) {a : Addr} :
    Span (literal base v) 8 a → Span base 104 a := by
  have addr : literal base v = base + BitVec.ofNat 64 (56 + 16 * row v) := by
    simp [literal, literalOffset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [addr]
  exact subspan (by have bound := row_bound v; omega)

private theorem literal_right_inside (base : Addr) (v : Version) {a : Addr} :
    Span (literal base v + 8) 8 a → Span base 104 a := by
  have addr : literal base v + 8 = base + BitVec.ofNat 64 (56 + 16 * row v + 8) := by
    simp [literal, literalOffset, BitVec.ofNat_add, BitVec.add_assoc]
  rw [addr]
  exact subspan (by have bound := row_bound v; omega)

private theorem accesses (base : Addr) (s : State) (event)
    (member : event ∈ callTrace base s) (p : Addr) (width : Nat) (w : Bool)
    (known : event.2 = some (p, width, w)) (i : Fin width) :
    AllowedAccess base s (p + BitVec.ofNat 64 i.val) w := by
  obtain ⟨k, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl (subspan (offset := 640) (by decide) ⟨i, i.isLt, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inl (subspan (offset := 688) (by decide) ⟨i, i.isLt, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr (.inl ⟨i, i.isLt, rfl⟩)
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr (.inr (literal_inside _ _ ⟨i, i.isLt, rfl⟩))
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact .inr (.inr (literal_right_inside _ _ ⟨i, i.isLt, rfl⟩))
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact ⟨i, by have hi := i.isLt; unfold outputBytes; omega, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj known |> Prod.mk.inj
    exact subspan (offset := 8) (by decide) ⟨i, i.isLt, rfl⟩
  · contradiction

private theorem write_cells (s : State) (writes : List (Addr × BitVec 8)) (address : Addr)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun w member => separate w (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]

private theorem output_halves (p : Addr) : Disjoint p 8 (p + 8) 8 := by
  rintro a ⟨i, left, ea⟩ ⟨j, right, eb⟩
  have same := (BitVec.add_right_inj p).mp (ea.symm.trans
    (by simpa only [BitVec.add_assoc] using eb))
  have numbers := congrArg BitVec.toNat same
  change (BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 8 + BitVec.ofNat 64 j).toNat at numbers
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at numbers
  omega

set_option linter.unusedSimpArgs false in
theorem step_deterministic (base : BitVec 64) {s left right : State}
    (a : Step (program base) s left) (b : Step (program base) s right) : left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases a <;> cases b <;> simp_all [noHooks]

theorem steps_deterministic (base : BitVec 64) {n : Nat} {s left right : State}
    (a : StepsN (program base) n s left) (b : StepsN (program base) n s right) :
    left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step one rest ih =>
    cases b with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s e
    refine ⟨completed base s, serial e, completed_status _ _, completed_memory _ _, ?_, ?_⟩
    · rw [completed_memory, referenceMemory]
      let m := s.mem.write64 (output s) (result s).1
      have agree : Agree (m.write64 (output s + 8) (result s).2) m (output s) 8 :=
        Agree.write64 (fun _ _ => rfl) (output_halves _)
      rw [agree.read64, read64_after_write64]
    · rw [completed_memory, referenceMemory, read64_after_write64]
  · intro base s e
    have post := completed_return base s
    exact ⟨completed base s, serial e, post.1, post.2.1, post.2.2, completed_register base s⟩
  · intro base s e
    refine ⟨completed base s, serial e, ?_, ?_, accesses base s⟩
    · intro a outside
      rw [completed_memory, referenceMemory]
      have farFirst : ∀ i : Fin 8, a ≠ output s + BitVec.ofNat 64 i.val :=
        fun i same => outside ⟨i, by have hi := i.isLt; unfold outputBytes; omega, same⟩
      have farSecond : ∀ i : Fin 8, a ≠ output s + 8 + BitVec.ofNat 64 i.val :=
        fun i same => outside (subspan (offset := 8) (size := 8) (by decide) ⟨i, i.isLt, same⟩)
      rw [VarintLength.ARM64.write64_outside _ _ _ _ farSecond,
        VarintLength.ARM64.write64_outside _ _ _ _ farFirst]
    · intro a
      simp only [completed_memory, referenceMemory, Memory.write64, write8_perm]
  · intro base s e
    have steps : StepsN (program base) 14 s (completed base s) := (serial e).steps
    refine ⟨completed base s, serial e, steps, (completed_return base s).1,
      fun _ other => steps_deterministic base other steps, ?_⟩
    intro event member same
    obtain ⟨i, rfl⟩ := trace_member member
    exact e.returnOutside ⟨4 * i.val, by have hi := i.isLt; omega, same.symm⟩
  · intro base s e slots size peers
    have code (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (j : Fin 4) : event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      intro hit
      apply (peers w member).2
      left
      exact subspan (offset := 4 * i.val) (size := 4) (by have hi := i.isLt; omega) ⟨j, j.isLt, hit.symm⟩
    have data (w) (member : w ∈ slots.flatten) (event) (observed : event ∈ callTrace base s)
        (p : Addr) (n : Nat) (writing : Bool) (present : event.2 = some (p, n, writing))
        (i : Fin n) : p + BitVec.ofNat 64 i.val ≠ w.1 := by
      intro hit
      have access := hit ▸ accesses base s event observed p n writing present i
      apply (peers w member).2
      cases writing
      · rcases access with hc | hi | hl
        · exact .inr (.inl hc)
        · exact .inr (.inr (.inl hi))
        · exact .inl hl
      · exact .inr (.inr (.inr (.inl access)))
    refine ⟨completed base s, serial e, completed_memory _ _,
      retires_schedule (serial e) slots size code data, ?_⟩
    intro i
    dsimp only
    rw [write_cells _ _ _ (fun w member hit =>
      (peers w member).2 (.inr (.inr (.inr (.inl ⟨i, i.isLt, hit.symm⟩))))), completed_memory]
  · intro base s t es et cfg idx out bit12 bit13 which
    have same : chosen s = chosen t := by simp [chosen, bit12, bit13, which]
    refine ⟨completed base s, completed base t, serial es, serial et, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro i _
    unfold eventAt
    split <;> simp only [cfg, idx, out, same]
  · intro base s e
    exact ⟨completed base s, serial e, completed_memory _ _, completed_status _ _, completed_ambient _ _⟩
  · exact ⟨by decide +kernel, fun _ _ e => ⟨_, serial e, (serial e).steps⟩⟩
  · intro base s e
    have same : (ambient (completed base s)).trace = (ambient s).trace :=
      congrArg State.trace (completed_ambient base s)
    exact ⟨completed base s, serial e, same, completed_ambient _ _⟩

#print axioms equal

end Libp2p.GsProposal.ARM64
