import Models.ScoreDeliveryARM64Contract
import Proofs.BehaviourPenaltyARM64Add

namespace Libp2p.BehaviourPenalty.ARM64
open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem unpackRaw_eq (word : Word) :
    fpFormat64.unpackRaw word.toNat = (sign word, exponent word, fraction word) := by
  change
    (((word.toNat >>> 63) &&& 1) != 0, (word.toNat >>> 52) &&& (2^11 - 1),
      word.toNat &&& (2^52 - 1)) = _
  simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  have signBit : (word.toNat / 2^63 % 2 != 0) = sign word := by
    unfold sign BitVec.getLsbD
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have atMostOne (x : Nat) (bound : x < 2) : (x != 0) = decide (x = 1) := by
      have h : x = 0 ∨ x = 1 := by omega
      rcases h with rfl | rfl <;> decide
    exact atMostOne _ (Nat.mod_lt _ (by decide))
  rw [signBit]
  rfl


theorem magnitudeNat (x : Word) : (ScoreDelivery.magnitude x).toNat = x.toNat % 2^63 := by
  rw [ScoreDelivery.magnitude,BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem nanEq (x : Word) : ScoreDelivery.nan x = isNaN x := by
  change decide (2047 * 2^52 < (ScoreDelivery.magnitude x).toNat) = _
  rw [magnitudeNat]
  unfold isNaN exponent fraction
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
  omega

private theorem mask (x : Word) : (x &&& 0x8000000000000#64 = 0) ↔ x.getLsbD 51 = false := by
  constructor
  · intro h
    have bit := congrArg (fun w : Word => w.getLsbD 51) h
    simpa [BitVec.getLsbD_and] using bit
  intro h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases r : i = 51
  · subst i; rw [h];rfl
  have no : (0x8000000000000#64).getLsbD i = false := by
    rw [BitVec.getLsbD_ofNat]
    simp only [hi,decide_true,Bool.true_and]
    change (2^51 : Nat).testBit i = false
    rw [Nat.testBit_two_pow]
    simp [Ne.symm r]
  simp [no]

theorem signalEq (x : Word) : ScoreDelivery.signaling x = isSignaling x := by
  rw [ScoreDelivery.signaling,nanEq,isSignaling]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,mask]
  unfold BitVec.getLsbD fraction
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  omega

def tag : UnpackedFp → Option Bool
  | .nan b => some b
  | _ => none

theorem tagEq (x : Word) :
    tag (fpFormat64.unpackFp x) = if ScoreDelivery.nan x then some (ScoreDelivery.signaling x) else none := by
  rw [nanEq,signalEq]
  unfold FpFormat.unpackFp
  dsimp only
  erw [unpackRaw_eq x]
  rw [show fpFormat64.maxExp = 2047 by decide,show fpFormat64.fracBits - 1 = 51 by decide]
  by_cases e : exponent x = 2047
  · by_cases z : fraction x = 0
    · simp [e,z,isNaN,tag]
    simp [e,z,isNaN,isSignaling,tag,Nat.shiftRight_eq_div_pow,Nat.and_one_is_mod]
    have bound : fraction x < 2^52 := Nat.mod_lt _ (by decide)
    rw [show (fraction x != 0) = true by simp [z],Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    omega
  simp only [beq_iff_eq,e,if_false]
  split <;> simp [isNaN,e,tag]

theorem addOneEq (x : Word) :
    fpAdd fpFormat64 .RNE x 0x3ff0000000000000 =
      ((ScoreDelivery.increase .arm64 x).1, stickyBits (ScoreDelivery.increase .arm64 x).2) := by
  have add := fpAdd_count x 0x3ff0000000000000 (by decide) (by decide)
  unfold ScoreDelivery.increase update
  rw [show roundedCount 1 = (0x3ff0000000000000, {}) by decide +kernel]
  apply Prod.ext
  · exact add.1
  erw [add.2]
  simp [stickyBits,addFlags,roundFlags,BitVec.or_assoc]

end Libp2p.BehaviourPenalty.ARM64
