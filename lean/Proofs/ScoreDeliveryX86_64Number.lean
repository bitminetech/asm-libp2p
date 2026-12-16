import Proofs.ScoreDeliveryARM64Number
import Proofs.BehaviourPenaltyX86_64Add
import Models.ScoreDeliveryX86_64Contract

namespace Libp2p.ScoreDelivery.X86_64
open X86 X86.SoftFloat
open BehaviourPenalty (isNaN isInfinity isSignaling exponent fraction isSubnormal)
open BehaviourPenalty.X86_64 (stickyBits)
open BehaviourPenalty.ARM64 (nanEq signalEq magnitudeNat)

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem fields (x : Word) :
    (binary64.expo x).toNat = exponent x ∧ (binary64.mant x).toNat = fraction x := by
  constructor
  · rw [Fmt.expo, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    change (x.toNat >>> 52) &&& (2^11 - 1) = exponent x
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl
  · rw [Fmt.mant, BitVec.toNat_and]
    change x.toNat &&& (2^52 - 1) = fraction x
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl

private theorem wordEquality (a b : Word) : (a == b) = (a.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_inj]

private theorem modelFlags (x : Word) :
    binary64.isNaN x = isNaN x ∧ binary64.isInf x = isInfinity x ∧
    binary64.isDenormal x = isSubnormal x ∧ binary64.isSNaN x = isSignaling x := by
  have bits := fields x
  have eMax : (((1 <<< binary64.ew) - 1 : Word)).toNat = 2047 := by decide +kernel
  have bne (a b : Word) : (a != b) = (a.toNat != b.toNat) := by
    simp only [bne, wordEquality]
  have n : binary64.isNaN x = isNaN x := by
    simp only [Fmt.isNaN, isNaN, wordEquality, bne, bits.1, bits.2, eMax]
    rfl
  have quiet : (!x.getLsbD 51) = decide (fraction x < 2^51) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have eq : x.toNat / 2^51 % 2 = fraction x / 2^51 :=
      (Nat.mod_mul_right_div_self x.toNat (2^51) 2).symm
    refine (congrArg (fun q : Nat => !(decide (q = 1))) eq).trans ?_
    have bound : fraction x < 2^52 := Nat.mod_lt _ (by decide)
    have qBound : fraction x / 2^51 < 2 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^51)).2 bound
    by_cases small : fraction x < 2^51
    · have zero := Nat.div_eq_of_lt small
      simp [zero, small]
    · have one : fraction x / 2^51 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ qBound)
        ((Nat.le_div_iff_mul_le (by decide : 0 < 2^51)).2 (by omega))
      simp [one, small]
  exact ⟨n, by simp only [Fmt.isInf, isInfinity, wordEquality, bits.1, bits.2, eMax]; rfl,
    by simp only [Fmt.isDenormal, isSubnormal, wordEquality, bne, bits.1, bits.2]; rfl,
    by
      unfold Fmt.isSNaN isSignaling
      rw [n]
      change (isNaN x && (!x.getLsbD 51)) = _
      rw [quiet]⟩


theorem modelNan (x : Word) : binary64.isNaN x = nan x :=
  (modelFlags x).1.trans (nanEq x).symm

theorem modelSignal (x : Word) : binary64.isSNaN x = signaling x :=
  (modelFlags x).2.2.2.trans (signalEq x).symm

theorem modelDenormal (x : Word) : binary64.isDenormal x = denormal x := by
  rw [(modelFlags x).2.2.1,denormal,zero,isSubnormal]
  change _ = (!_ && decide ((magnitude x).toNat < 2^52))
  rw [wordEquality,magnitudeNat]
  unfold exponent fraction
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',beq_eq_false_iff_ne,BitVec.toNat_zero]
  change (x.toNat / 2^52 % 2048 = 0 ∧ x.toNat % 2^52 ≠ 0) ↔ (x.toNat % 2^63 ≠ 0 ∧ x.toNat % 2^63 < 2^52)
  omega

theorem addOneEq (x : Word) :
    faddsub binary64 0 false x 0x3ff0000000000000 =
      ((increase .x86_64 x).1, stickyBits (increase .x86_64 x).2) := by
  have h := BehaviourPenalty.X86_64.faddsub_count x 0x3ff0000000000000 (by decide) (by decide) (by decide)
  unfold BehaviourPenalty.X86_64.AdditionCorrect at h
  unfold increase BehaviourPenalty.update
  rw [show BehaviourPenalty.roundedCount 1 = (0x3ff0000000000000, {}) by decide +kernel]
  rw [h]
  simp only [BehaviourPenalty.X86_64.addFlags,BehaviourPenalty.X86_64.x86RoundFlags,
    BehaviourPenalty.X86_64.operandFlag,stickyBits,Bool.or_false,show (BehaviourPenalty.Profile.x86_64 == .x86_64) = true by decide,Bool.true_and]
  rfl

theorem cmpFlags (a b : Word) : preFlags binary64 false a b =
    stickyBits (minimumFlags .x86_64 a b) := by
  simp only [preFlags,modelNan,modelSignal,modelDenormal,stickyBits,minimumFlags,
    show (BehaviourPenalty.Profile.x86_64 == .x86_64) = true by decide,Bool.true_and,Bool.false_or]
  unfold signaling
  cases nan a <;> cases nan b <;> simp [fIE,fDE]

theorem minFlags (a b : Word) (h : fcmp binary64 a b ≠ .unord) :
    preFlags binary64 true a b = preFlags binary64 false a b := by
  have ok : (binary64.isNaN a || binary64.isNaN b) = false := by
    cases e : (binary64.isNaN a || binary64.isNaN b)
    · rfl
    exact False.elim (h (by rw [fcmp,if_pos e]))
  simp [preFlags,ok,Bool.or_eq_false_iff.mp ok]

private theorem nanAdd (f : Fmt) (a b : Word) (h : (f.isNaN a || f.isNaN b) = true) :
    faddsub f 0 false a b =
    (((if f.isNaN a then a else b) ||| (1 <<< (f.mw-1))) &&& ((1 <<< f.w)-1),
      if f.isSNaN a || f.isSNaN b then fIE else 0) := by
  unfold faddsub
  cases ha : f.isNaN a <;> cases hb : f.isNaN b <;> simp only [ha,hb,Bool.false_eq_true,if_false,if_true] at h ⊢ <;> first | rfl | contradiction

theorem unordered (a b : Word) (h : fcmp binary64 a b = .unord) :
    faddsub binary64 0 false a b =
      (minimum .x86_64 a b,preFlags binary64 false a b) := by
  have n : (binary64.isNaN a || binary64.isNaN b) = true := by
    unfold fcmp at h
    split at h
    · assumption
    repeat first | split at h | contradiction
  rw [nanAdd _ _ _ n,preFlags,if_pos n]
  rw [modelNan,modelNan] at n
  rw [minimum,if_pos n,modelNan]
  simp only [show ((1 <<< binary64.w)-1 : Word) = BitVec.allOnes 64 by decide,BitVec.and_allOnes,Bool.false_or]
  split <;> rfl

end Libp2p.ScoreDelivery.X86_64
