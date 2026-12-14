import Proofs.DecayX86_64Encoding
import Init.Data.BitVec.Lemmas

namespace Libp2p.Decay.X86_64

open X86.SoftFloat

set_option maxRecDepth 1000
set_option maxHeartbeats 5000000

private theorem exponent_eq (word : Word) : (binary64.expo word).toNat = exponent word := by
  unfold Fmt.expo exponent
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
  change (word.toNat >>> 52) &&& (2^11 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

private theorem fraction_eq (word : Word) : (binary64.mant word).toNat = fraction word := by
  unfold Fmt.mant fraction
  rw [BitVec.toNat_and]
  change word.toNat &&& (2^52 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem magnitude_eq (word : Word) : (binary64.mag word).toNat = magnitude word := by
  unfold Fmt.mag magnitude
  rw [BitVec.toNat_and]
  change word.toNat &&& (2^63 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem nan_eq (word : Word) : binary64.isNaN word = isNaN word := by
  unfold Fmt.isNaN isNaN
  have exp : (binary64.expo word == ((1 <<< binary64.ew) - 1)) = (exponent word == 2047) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, exponent_eq]
    rfl
  have frac : (binary64.mant word != 0) = (fraction word != 0) := by
    apply congrArg not
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, fraction_eq]
    rfl
  rw [exp, frac]

private theorem zero_eq (word : Word) : binary64.isZero word = isZero word := by
  unfold Fmt.isZero isZero
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← BitVec.toNat_inj, magnitude_eq]
  rfl

private theorem inf_eq (word : Word) : binary64.isInf word = isInfinity word := by
  unfold Fmt.isInf isInfinity
  have exp : (binary64.expo word == ((1 <<< binary64.ew) - 1)) = (exponent word == 2047) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, exponent_eq]
    rfl
  have frac : (binary64.mant word == 0) = (fraction word == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, fraction_eq]
    rfl
  rw [exp, frac]

private theorem sign_eq (word : Word) : binary64.sign word = sign word := rfl

private theorem unpack (word : Word) : sig binary64 word = (significand word, power word) := by
  unfold sig significand power
  rw [exponent_eq, fraction_eq]
  change (if exponent word == 0 then (fraction word, -1074) else
    (fraction word + 2^52, (exponent word : Int) - 1023 - 52)) = _
  by_cases zero : exponent word = 0
  · simp [zero]
  · have maxEq := Nat.max_eq_right (show 1 ≤ exponent word by omega)
    simp [zero, maxEq, Nat.add_comm]
    omega

private theorem zero_components (word : Word) :
    isZero word = (exponent word == 0 && fraction word == 0) := by
  unfold isZero magnitude exponent fraction
  have p : 2^63 = 2^52 * 2048 := by decide +kernel
  rw [p, ← Nat.mod_mul_right_div_self word.toNat (2^52) 2048,
    ← Nat.mod_mul_right_mod word.toNat (2^52) 2048]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true]
  generalize h : word.toNat % (2^52 * 2048) = mag
  constructor
  · intro eq
    simp [eq]
  · intro ⟨exp, frac⟩
    have full := Nat.mod_add_div mag (2^52)
    omega

private theorem significand_nonzero (word : Word) (live : isZero word = false) :
    significand word ≠ 0 := by
  rw [zero_components] at live
  unfold significand
  by_cases exponentZero : exponent word = 0
  · simpa [exponentZero] using live
  · simp [exponentZero]

private theorem encoded_zero (negative : Bool) :
    (if negative then (((1 : Nat) <<< (binary64.ew + binary64.mw)) : Word) else 0) = encode negative 0 0 := by
  cases negative <;> decide +kernel

private theorem encoded_infinity (negative : Bool) :
    ((if negative then (((1 : Nat) <<< (binary64.ew + binary64.mw)) : Word) else 0) |||
       (((((1 : Nat) <<< binary64.ew) - 1) <<< binary64.mw : Nat) : Word)) = encode negative 2047 0 := by
  cases negative <;> decide +kernel

private theorem finite_zero (a b : Word)
    (zero : isZero a = true ∨ isZero b = true) :
    (finiteProduct a b).1 = encode (sign a != sign b) 0 0 := by
  have z (word : Word) (h : isZero word = true) : significand word = 0 := by
    have parts : exponent word = 0 ∧ fraction word = 0 := by simpa [zero_components] using h
    simp [significand, parts.1, parts.2]
  unfold finiteProduct roundProduct
  rcases zero with ha | hb
  · rw [z a ha, Nat.zero_mul]
    rfl
  · rw [z b hb, Nat.mul_zero]
    rfl

private theorem foldFlags (pair : Word × BitVec 32) (extra : BitVec 32) :
    (let (bits, flags) := pair; (bits, flags ||| extra)).1 = pair.1 := by
  cases pair
  rfl

attribute [local irreducible] roundPack

private theorem quiet_mask : (((1 : Nat) <<< (binary64.mw - 1)) : Word) = 0x0008000000000000 := by
  decide +kernel

private theorem lane_mask : (((1 : Nat) <<< binary64.w) : Word) - 1 = BitVec.allOnes 64 := by
  decide +kernel

private def lane (f : Fmt) : Word := (((1 : Nat) <<< f.w) : Word) - 1
private def quiet (f : Fmt) : Word := ((1 : Nat) <<< (f.mw - 1))
private def signed (f : Fmt) (negative : Bool) : Word :=
  if negative then (((1 : Nat) <<< (f.ew + f.mw)) : Word) else 0
private def infinity (f : Fmt) : Word := (((1 : Nat) <<< f.ew) - 1) <<< f.mw
private def indefinite (f : Fmt) : Word := signed f true ||| infinity f ||| quiet f

private theorem fmul_nan_left (f : Fmt) (a b : Word) (h : f.isNaN a = true) :
    (fmul f 0 a b).1 = (a ||| quiet f) &&& lane f := by
  unfold fmul
  rw [if_pos h]
  rfl

private theorem fmul_nan_right (f : Fmt) (a b : Word)
    (left : f.isNaN a = false) (right : f.isNaN b = true) :
    (fmul f 0 a b).1 = (b ||| quiet f) &&& lane f := by
  unfold fmul
  simp only [left, Bool.false_eq_true, if_false, right, if_true]
  rfl

private theorem fmul_infinite (f : Fmt) (a b : Word)
    (an : f.isNaN a = false) (bn : f.isNaN b = false) (inf : (f.isInf a || f.isInf b) = true) :
    (fmul f 0 a b).1 = if f.isZero a || f.isZero b then indefinite f
      else signed f (f.sign a != f.sign b) ||| infinity f := by
  unfold fmul
  simp only [an, bn, Bool.false_eq_true, if_false, inf, if_true]
  cases h : f.isZero a || f.isZero b <;> rfl

private theorem fmul_zero (f : Fmt) (a b : Word) (an : f.isNaN a = false) (bn : f.isNaN b = false)
    (inf : (f.isInf a || f.isInf b) = false) (zero : (f.isZero a || f.isZero b) = true) :
    (fmul f 0 a b).1 = signed f (f.sign a != f.sign b) := by
  unfold fmul
  simp only [an, bn, Bool.false_eq_true, if_false, inf, if_true, zero]
  rfl

private theorem fmul_finite_live (f : Fmt) (a b : Word) (an : f.isNaN a = false) (bn : f.isNaN b = false)
    (inf : (f.isInf a || f.isInf b) = false) (az : f.isZero a = false) (bz : f.isZero b = false) :
    (fmul f 0 a b).1 =
      (roundPack f 0 (f.sign a != f.sign b) ((sig f a).1 * (sig f b).1)
        ((sig f a).2 + (sig f b).2)).1 := by
  unfold fmul
  simp only [an, bn, Bool.false_eq_true, if_false, inf, az, bz, Bool.or_false]

private theorem mul_nan_left (a b : Word) (h : isNaN a = true) :
    (fmul binary64 0 a b).1 = a ||| 0x0008000000000000 := by
  rw [fmul_nan_left _ _ _ (by rwa [nan_eq]), quiet, lane, quiet_mask, lane_mask, BitVec.and_allOnes]

private theorem mul_nan_right (a b : Word) (left : isNaN a = false) (right : isNaN b = true) :
    (fmul binary64 0 a b).1 = b ||| 0x0008000000000000 := by
  rw [fmul_nan_right _ _ _ (by rwa [nan_eq]) (by rwa [nan_eq]), quiet, lane, quiet_mask, lane_mask, BitVec.and_allOnes]

private theorem mul_infinite (a b : Word)
    (an : isNaN a = false) (bn : isNaN b = false) (inf : (isInfinity a || isInfinity b) = true) :
    (fmul binary64 0 a b).1 = if isZero a || isZero b then 0xfff8000000000000
      else encode (sign a != sign b) 2047 0 := by
  rw [fmul_infinite _ _ _ (by rwa [nan_eq]) (by rwa [nan_eq]) (by rwa [inf_eq, inf_eq])]
  rw [zero_eq, zero_eq, sign_eq, sign_eq]
  cases h : isZero a || isZero b
  · exact encoded_infinity _
  · have bits : indefinite binary64 = 0xfff8000000000000 := by decide +kernel
    simp only [bits, eq_self, if_true]

private theorem mul_zero (a b : Word) (an : isNaN a = false) (bn : isNaN b = false)
    (inf : (isInfinity a || isInfinity b) = false) (zero : (isZero a || isZero b) = true) :
    (fmul binary64 0 a b).1 = encode (sign a != sign b) 0 0 := by
  rw [fmul_zero _ _ _ (by rwa [nan_eq]) (by rwa [nan_eq]) (by rwa [inf_eq, inf_eq])
    (by rwa [zero_eq, zero_eq]), sign_eq, signed]
  exact encoded_zero _

private theorem mul_finite_live (a b : Word) (an : isNaN a = false) (bn : isNaN b = false)
    (inf : (isInfinity a || isInfinity b) = false) (az : isZero a = false) (bz : isZero b = false) :
    (fmul binary64 0 a b).1 = (finiteProduct a b).1 := by
  rw [fmul_finite_live _ _ _ (by rwa [nan_eq]) (by rwa [nan_eq]) (by rwa [inf_eq, inf_eq])
    (by rwa [zero_eq]) (by rwa [zero_eq]), sign_eq, sign_eq, unpack, unpack]
  exact roundPack_value _ _ (Nat.mul_ne_zero (significand_nonzero a az) (significand_nonzero b bz)) _

private theorem nonzero_infinity (w : Word) (inf : isInfinity w = true) : isZero w = false := by
  have parts : exponent w = 2047 ∧ fraction w = 0 := by simpa [isInfinity] using inf
  simp [zero_components, parts.1]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem mul_value (a b : Word) : (fmul binary64 0 a b).1 = x86Product a b := by
  unfold x86Product canonicalProduct
  cases an : isNaN a <;> cases bn : isNaN b
  · simp only [an, bn, Bool.false_eq_true, Bool.or_false, if_false]
    cases ai : isInfinity a <;> cases bi : isInfinity b
    · simp only [ai, bi, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, if_false]
      cases az : isZero a <;> cases bz : isZero b
      · exact mul_finite_live a b an bn (by rw [ai, bi]; rfl) az bz
      · rw [finite_zero a b (.inr bz)]
        exact mul_zero a b an bn (by rw [ai, bi]; rfl) (by rw [az, bz]; rfl)
      · rw [finite_zero a b (.inl az)]
        exact mul_zero a b an bn (by rw [ai, bi]; rfl) (by rw [az, bz]; rfl)
      · rw [finite_zero a b (.inl az)]
        exact mul_zero a b an bn (by rw [ai, bi]; rfl) (by rw [az, bz]; rfl)
    · have h := mul_infinite a b an bn (by rw [bi]; simp)
      have bz := nonzero_infinity b bi
      rw [bz, Bool.or_false] at h
      simp only [ai, bi, Bool.false_and, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_or, Bool.or_true, eq_self, if_true, Prod.fst]
      by_cases z : isZero a = true
      · simpa only [if_pos z] using h
      · simpa only [if_neg z] using h
    · have h := mul_infinite a b an bn (by rw [ai]; simp)
      have az := nonzero_infinity a ai
      rw [az, Bool.false_or] at h
      simp only [ai, bi, az, Bool.false_and, Bool.true_and, Bool.or_false, Bool.true_or, if_true, Prod.fst]
      by_cases z : isZero b = true
      · simpa only [if_pos z] using h
      · simpa only [if_neg z] using h
    · have h := mul_infinite a b an bn (by rw [ai]; simp)
      have az := nonzero_infinity a ai
      have bz := nonzero_infinity b bi
      rw [az, bz, Bool.or_false] at h
      simp only [ai, bi, az, bz, Bool.and_false, Bool.or_false, Bool.false_eq_true, Bool.or_true, eq_self, if_false, if_true,
        Prod.fst]
      exact h
  · exact mul_nan_right a b an bn
  · exact mul_nan_left a b an
  · exact mul_nan_left a b an

private theorem positive_magnitude (word : Word) : sign (binary64.mag word) = false := by
  unfold Fmt.mag sign
  rw [BitVec.getLsbD_and]
  have mask : (((((1 : Nat) <<< (binary64.ew + binary64.mw)) : Word) - 1).getLsbD 63) = false := by decide +kernel
  rw [mask, Bool.and_false]

private theorem magnitude_idempotent (word : Word) :
    magnitude (binary64.mag word) = magnitude word := by
  unfold magnitude
  rw [magnitude_eq]
  exact Nat.mod_mod _ _

private theorem magnitude_nan (word : Word) :
    isNaN (binary64.mag word) = isNaN word := by
  have pow : 2^63 = 2^52 * 2048 := by decide +kernel
  have e : exponent (binary64.mag word) = exponent word := by
    unfold exponent
    rw [magnitude_eq]
    unfold magnitude
    rw [pow, Nat.mod_mul_right_div_self, Nat.mod_mod]
  have m : fraction (binary64.mag word) = fraction word := by
    unfold fraction
    rw [magnitude_eq]
    unfold magnitude
    rw [pow, Nat.mod_mul_right_mod]
  simp only [isNaN, e, m]

private theorem compare_unsigned (productNaN thresholdNaN thresholdNegative : Bool)
    (product threshold : Nat) :
    ((if thresholdNaN || productNaN then FCmp.unord
      else if (threshold == 0) && (product == 0) then FCmp.eq
      else if thresholdNegative then (if thresholdNegative then FCmp.lt else FCmp.gt)
      else if threshold == product then FCmp.eq
      else if decide (threshold < product) != thresholdNegative then FCmp.lt else FCmp.gt) == FCmp.gt) =
      (!productNaN && !thresholdNaN && !thresholdNegative && decide (product < threshold)) := by
  cases productNaN <;> cases thresholdNaN <;> cases thresholdNegative <;> try rfl
  · by_cases bothZero : threshold = 0 ∧ product = 0
    · rcases bothZero with ⟨rfl,rfl⟩
      rfl
    · have nz : ((threshold == 0) && (product == 0)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [Bool.and_eq_true] at h
        exact bothZero ⟨beq_iff_eq.mp h.1, beq_iff_eq.mp h.2⟩
      have lessCases : ((if threshold == product then FCmp.eq
          else if threshold < product then FCmp.lt else FCmp.gt) == FCmp.gt) =
            decide (product < threshold) := by
        by_cases equal : threshold = product
        · subst threshold
          simp only [beq_self_eq_true, if_true, Nat.lt_irrefl, decide_false]
          rfl
        · by_cases order : threshold < product
          · have opposite : ¬ product < threshold := by omega
            simp only [beq_eq_false_iff_ne.mpr equal, Bool.false_eq_true, if_false, if_pos order,
              opposite, decide_false]
            rfl
          · have opposite : product < threshold := by omega
            simp only [beq_eq_false_iff_ne.mpr equal, Bool.false_eq_true, if_false, if_neg order,
              opposite, decide_true]
            rfl
      simpa only [Bool.or_false, Bool.not_false, Bool.true_and, nz, Bool.bne_false, decide_eq_true_eq, Bool.false_eq_true, if_false] using lessCases
  · cases nz : (threshold == 0) && (product == 0) <;> rfl

theorem compare_below (product threshold : Word) :
    (fcmp binary64 threshold (binary64.mag product) == .gt) = below product threshold := by
  unfold fcmp below
  simp only [nan_eq, magnitude_nan, zero_eq, sign_eq, positive_magnitude, Bool.bne_false]
  have magEq : (binary64.mag threshold == binary64.mag (binary64.mag product)) =
      (magnitude threshold == magnitude product) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, ← BitVec.toNat_inj, magnitude_eq, magnitude_idempotent]
  have magLess : (binary64.mag threshold < binary64.mag (binary64.mag product)) ↔
      magnitude threshold < magnitude product := by
    change (binary64.mag threshold).toNat < (binary64.mag (binary64.mag product)).toNat ↔ _
    rw [magnitude_eq, magnitude_eq, magnitude_idempotent]
  have z : isZero (binary64.mag product) = isZero product := by simp only [isZero, magnitude_idempotent]
  rw [magEq, z]
  unfold isZero
  simp only [magLess]
  exact compare_unsigned (isNaN product) (isNaN threshold) (sign threshold)
    (magnitude product) (magnitude threshold)

end Libp2p.Decay.X86_64
