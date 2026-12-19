import Proofs.ScoreMeshLeaveRISCV64Stage

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open BehaviourPenalty (sign isNaN exponent fraction)
open BehaviourPenalty.RISCV64 (branchTaken lessWord lessEqualWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem nanTest (x : Word) :
    branchTaken .BLTU (2047#64 <<< (53 : Nat)) (x <<< (1 : Nat)) = isNaN x := by
  apply Bool.eq_iff_iff.mpr
  rw [branchTaken,lessWord]
  change 18437736874454810624 < (Sum.key x).toNat ↔ _
  rw [Sum.key_nat]
  simp only [isNaN, Bool.and_eq_true, beq_iff_eq,bne_iff_ne,exponent,fraction]
  omega

theorem bothZero (x y : Word) :
    branchTaken .BEQ ((x <<< (1 : Nat)) ||| (y <<< (1 : Nat))) 0#64 =
      (Decay.isZero x && Decay.isZero y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [branchTaken,beq_iff_eq,Decay.isZero,Bool.and_eq_true,Decay.magnitude]
  have pair (u v : Word) : u ||| v = 0#64 ↔ u = 0#64 ∧ v = 0#64 := by
    constructor
    · intro h
      constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i <;>
        have z := congrArg (fun w : Word => w.getLsbD i) h <;>
        simp only [BitVec.getLsbD_or,BitVec.getLsbD_zero,Bool.or_eq_false_iff] at z ⊢
      · exact fun _ => z.1
      · exact fun _ => z.2
    · rintro ⟨rfl,rfl⟩;rfl
  rw [pair, ← BitVec.toNat_inj, ← BitVec.toNat_inj (x := y <<< (1 : Nat))]
  change (Sum.key x).toNat = 0 ∧ (Sum.key y).toNat = 0 ↔ _
  rw [Sum.key_nat,Sum.key_nat]
  omega

theorem negative (x : Word) : branchTaken .BLT x 0#64 = sign x := by
  apply Bool.eq_iff_iff.mpr
  change decide (x.toInt < 0) = true ↔ _
  rw [decide_eq_true_eq,BitVec.toInt_eq_toNat_cond]
  unfold sign
  rw [BitVec.getLsbD_eq_getElem (by decide),BitVec.getElem_eq_testBit_toNat,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split <;> omega

theorem nonnegative (x : Word) : branchTaken .BGE x 0#64 = !sign x := by
  rw [← negative]
  apply Bool.eq_iff_iff.mpr
  change decide (0 ≤ x.toInt) = true ↔ (!decide (x.toInt < 0)) = true
  simp

theorem rangeTest (x y : Word) : branchTaken .BGEU y x = !(decide (y < x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [branchTaken,lessEqualWord]
  simp [BitVec.lt_def]

end Libp2p.ScoreMeshLeave.RISCV64
