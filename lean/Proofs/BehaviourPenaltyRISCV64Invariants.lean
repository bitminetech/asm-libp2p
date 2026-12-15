import Proofs.BehaviourPenaltyRISCV64Schedule

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchWord view_patch_peer)

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.refl _ _, .same _ _⟩

theorem Stable.put {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (r : Register) (v : RegisterType r) (changeable : volatile r = true)
    (notF : Register.fcsr ≠ r := by decide) (notM : Register.mstatus ≠ r := by decide) :
    Stable p initial (Discv5.RISCV64.LinuxRAM.put s r v) := by
  refine ⟨⟨?_, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2, ?_⟩
  case refine_2 =>
    rw [read_put_other _ _ _ _ notF, read_put_other _ _ _ _ notM]
    exact stable.control
  intro q keeps
  have other : q ≠ r := by
    intro same
    subst q
    rw [changeable] at keeps
    contradiction
  rw [read_put_other _ _ _ _ other]
  exact stable.1.registers q keeps

def writableGpr : regidx → Bool
  | .Regidx i => (i == 0#5) || volatile (physicalReg i.toNat).1

theorem Stable.gpr {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (r : regidx) (v : Word) (allowed : writableGpr r = true) :
    Stable p initial (replaceReg s v r) := by
  cases r with
  | Regidx i =>
    by_cases zero : i = 0#5
    · simp only [replaceReg, zero, if_true]
      exact stable
    · simp only [replaceReg, zero, if_false]
      change (((i : BitVec 5) == 0#5) || volatile (physicalReg i.toNat).1) = true at allowed
      have nonzero : ((i : BitVec 5) == 0#5) = false := beq_eq_false_iff_ne.mpr zero
      rw [nonzero, Bool.false_or] at allowed
      have safe : ∀ j : BitVec 5, Register.fcsr ≠ (physicalReg j.toNat).1 ∧
          Register.mstatus ≠ (physicalReg j.toNat).1 := by decide +kernel
      exact stable.put _ _ allowed (safe i).1 (safe i).2

theorem Stable.word {p : Placement} {initial s : Machine}
    (stable : Stable p initial s) (physical value : Word)
    (ordinary : ∀ i < 8, p.ordinary (addressAt physical i)) :
    Stable p initial (patchWord s physical value) := by
  let write := fun m i => patchByte m (addressAt physical i) ((value >>> (8 * i)).setWidth 8)
  change Stable p initial ((List.range 8).foldl write s)
  have preserves (steps : List Nat) (bounds : ∀ i ∈ steps, i < 8) (t : Machine)
      (h : Stable p initial t) : Stable p initial (steps.foldl write t) := by
    induction steps generalizing t with
    | nil => exact h
    | cons i rest ih =>
      apply ih (fun j hj => bounds j (by simp [hj]))
      refine ⟨⟨h.1.registers, h.1.tags, h.1.effects, h.1.cycles, h.1.choices⟩, h.2.trans ?_, h.control⟩
      exact RAMFrame.insert (ordinary i (bounds i (by simp))) _
  exact preserves _ (by simp) s stable

theorem patchWord_registers (s : Machine) (physical value : Word) :
    (patchWord s physical value).regs = s.regs := by
  let write := fun m i => patchByte m (addressAt physical i) ((value >>> (8 * i)).setWidth 8)
  change ((List.range 8).foldl write s).regs = s.regs
  generalize List.range 8 = steps
  induction steps generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    have same (t : Machine) : (write t i).regs = t.regs := rfl
    exact (ih _).trans (same _)

theorem RegisterView.patchWord {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (physical value : Word) : RegisterView (Libp2p.VarintLength.RISCV64.patchWord s physical value) t := by
  intro r
  cases r
  simpa only [projectReg, patchWord_registers] using view (.Regidx _)

theorem Stable.flags {p : Placement} {initial s : Machine} (stable : Stable p initial s)
    (control : BitVec 32) (status : BitVec 64) (flags : BitVec 5)
    (fc : s.regs.get? .fcsr = some control) (ms : s.regs.get? .mstatus = some status) :
    Stable p initial (Libp2p.RISCV64.FFlags.withFflags s control status flags) := by
  let rounding := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 flags
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  let result := Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put
    (Discv5.RISCV64.LinuxRAM.put (Discv5.RISCV64.LinuxRAM.put s .fcsr rounding) .fcsr sticky)
      .mstatus dirty) .mstatus sd
  change Stable p initial result
  refine ⟨⟨?_, stable.1.tags, stable.1.effects, stable.1.cycles, stable.1.choices⟩, stable.2, ?_⟩
  · intro q hq
    have a : q ≠ .fcsr := by intro eq; subst q; contradiction
    have b : q ≠ .mstatus := by intro eq; subst q; contradiction
    unfold result
    rw [read_put_other _ _ _ _ b, read_put_other _ _ _ _ b,
      read_put_other _ _ _ _ a, read_put_other _ _ _ _ a]
    exact stable.1.registers q hq
  · have prior := stable.control
    rw [fc, ms] at prior
    unfold result
    have other : Register.fcsr ≠ .mstatus := by decide
    simp only [read_put_other _ _ _ _ other, read_put]
    exact .flags prior flags

theorem RegisterView.flags {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (control : BitVec 32) (status : BitVec 64) (flags : BitVec 5) :
    RegisterView (Libp2p.RISCV64.FFlags.withFflags s control status flags) t := by
  let rounding := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 flags
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  intro r
  change projectReg (put (put (put (put s .fcsr rounding) .fcsr sticky) .mstatus dirty) .mstatus sd) r =
    some (t.read r)
  rw [project_put_non_gpr _ .mstatus _ rfl, project_put_non_gpr _ .mstatus _ rfl,
    project_put_non_gpr _ .fcsr _ rfl, project_put_non_gpr _ .fcsr _ rfl]
  exact view r

theorem view_word_outside (p : Placement) (s : Machine) (address physical value : Word)
    (outside : ∀ i < 8, p.physical address ≠ addressAt physical i) :
    (p.view (patchWord s physical value)).byteAt address = (p.view s).byteAt address := by
  let write := fun m i => patchByte m (addressAt physical i) ((value >>> (8 * i)).setWidth 8)
  change (p.view ((List.range 8).foldl write s)).byteAt address = _
  have same (steps : List Nat) (bounds : ∀ i ∈ steps, i < 8) (t : Machine) :
      (p.view (steps.foldl write t)).byteAt address = (p.view t).byteAt address := by
    induction steps generalizing t with
    | nil => rfl
    | cons i rest ih =>
      change (p.view (rest.foldl write (write t i))).byteAt address = _
      rw [ih (fun j member => bounds j (by simp [member]))]
      exact view_patch_peer p t _ address _ (outside i (bounds i (by simp)))
  exact same _ (by simp) s

theorem image_word {c : Call} {p : Placement} {initial s : Machine}
    (entry : Entry c p initial) (rom : ImageMapped (p.view s) c.base) (value : Word) :
    ImageMapped (p.view (patchWord s (p.physical c.counter) value)) c.base := by
  intro i inImage
  have fits : image.length ≤ executableExtent := by decide +kernel
  refine (view_word_outside p s _ _ _ (fun j bound => ?_)).trans (rom i inImage)
  rw [← entry.writableContiguous j bound]
  exact entry.separateCode i (by omega) j bound

theorem fflags_registers (s : Machine) (control : BitVec 32) (status : BitVec 64) (flags : BitVec 5) :
    let final := Libp2p.RISCV64.FFlags.withFflags s control status flags
    final.regs.get? .fcsr = some (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)) 4 0 flags) ∧
    final.regs.get? .mstatus = some (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1) := by
  let rounding := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let sticky := Sail.BitVec.updateSubrange rounding 4 0 flags
  let dirty := Sail.BitVec.updateSubrange status 14 13 3#2
  let sd := Sail.BitVec.updateSubrange dirty 63 63 1#1
  let final := put (put (put (put s .fcsr rounding) .fcsr sticky) .mstatus dirty) .mstatus sd
  change final.regs.get? .fcsr = some sticky ∧ final.regs.get? .mstatus = some sd
  refine ⟨?_, read_put _ _ _⟩
  unfold final
  have other : Register.fcsr ≠ .mstatus := by decide
  simp only [read_put_other _ _ _ _ other, read_put]

end Libp2p.BehaviourPenalty.RISCV64
