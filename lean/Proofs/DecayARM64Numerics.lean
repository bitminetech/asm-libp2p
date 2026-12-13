import Proofs.DecayARM64Rounding
import Init.Data.BitVec.Lemmas

namespace Libp2p.Decay.ARM64

open Arm64

private theorem unpackRaw_eq (word : BitVec fpFormat64.width) :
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

private theorem fp_sign (word : Word) : word.msb = sign word := rfl

private theorem finite_unpack (word : Word) (finite : exponent word ≠ 2047)
    (nonzero : exponent word ≠ 0 ∨ fraction word ≠ 0) :
    fpFormat64.unpackFp word = .finite (sign word) (significand word) (power word) := by
  unfold FpFormat.unpackFp
  dsimp only
  rw [unpackRaw_eq word]
  change
    (if (exponent word == 2047) = true then _
      else if (exponent word == 0 && fraction word == 0) = true then _
      else let (s, sig, e) := fpFormat64.unpackFinite word.toNat; UnpackedFp.finite s sig e) = _
  have notzero : ¬ (exponent word = 0 ∧ fraction word = 0) := fun h => nonzero.elim (· h.1) (· h.2)
  simp only [beq_iff_eq, Bool.and_eq_true, finite, notzero, if_false]
  unfold FpFormat.unpackFinite significand power
  have raw : fpFormat64.unpackRaw word.toNat = (sign word, exponent word, fraction word) := unpackRaw_eq word
  rw [raw]
  by_cases subnormal : exponent word = 0
  · simp only [subnormal]
    rfl
  · simp only [beq_iff_eq, if_neg subnormal]
    have frac : fraction word < 2^52 := Nat.mod_lt _ (by decide)
    have bits : (2^52 ||| fraction word) = 2^52 + fraction word :=
      (Nat.two_pow_add_eq_or_of_lt frac 1).symm
    have pow : max 1 (exponent word) = exponent word := Nat.max_eq_right (by omega)
    rw [pow]
    change (UnpackedFp.finite _ (2^52 ||| fraction word) _) = _
    rw [bits]
    have scale : Int.ofNat (exponent word) - fpFormat64.bias - Int.ofNat fpFormat64.fracBits =
        Int.ofNat (exponent word) - 1075 := by
      change Int.ofNat (exponent word) - 1023 - 52 = Int.ofNat (exponent word) - 1075
      omega
    rw [scale]

private theorem known_zero_unpack (word : Word) (expZero : exponent word = 0)
    (fracZero : fraction word = 0) : fpFormat64.unpackFp word = .zero (sign word) := by
  unfold FpFormat.unpackFp
  dsimp only
  rw [unpackRaw_eq word, expZero, fracZero]
  rfl

theorem finite_mul_value (a b : Word) (aFinite : exponent a ≠ 2047)
    (bFinite : exponent b ≠ 2047) :
    (fpMul fpFormat64 .RNE a b).1 = (finiteProduct a b).1 := by
  unfold fpMul processNaNs2
  dsimp only
  by_cases aZero : exponent a = 0 ∧ fraction a = 0
  · rw [known_zero_unpack a aZero.1 aZero.2]
    by_cases bZero : exponent b = 0 ∧ fraction b = 0
    · rw [known_zero_unpack b bZero.1 bZero.2]
      simp only
      unfold finiteProduct roundProduct significand
      simp only [aZero.1, aZero.2, if_true, Nat.zero_mul]
      exact pack_eq (sign a != sign b) 0 0 (by decide) (by decide)
    · have live : exponent b ≠ 0 ∨ fraction b ≠ 0 := by omega
      rw [finite_unpack b bFinite live]
      simp only
      unfold finiteProduct roundProduct significand
      simp only [aZero.1, aZero.2, if_true, Nat.zero_mul]
      exact pack_eq (sign a != sign b) 0 0 (by decide) (by decide)
  · have live : exponent a ≠ 0 ∨ fraction a ≠ 0 := by omega
    rw [finite_unpack a aFinite live]
    by_cases bZero : exponent b = 0 ∧ fraction b = 0
    · rw [known_zero_unpack b bZero.1 bZero.2]
      simp only
      unfold finiteProduct roundProduct significand
      simp only [bZero.1, bZero.2, if_true, Nat.mul_zero]
      exact pack_eq (sign a != sign b) 0 0 (by decide) (by decide)
    · have liveB : exponent b ≠ 0 ∨ fraction b ≠ 0 := by omega
      rw [finite_unpack b bFinite liveB]
      exact roundDyadic_value _ _ _

private theorem absNat (word : BitVec fpFormat64.width) :
    (fpAbs fpFormat64 word).toNat = magnitude word := by
  unfold fpAbs magnitude
  change (word &&& BitVec.ofNat fpFormat64.width (2^63 - 1)).toNat = _
  rw [BitVec.toNat_and]
  change word.toNat &&& (2^63 - 1) = _
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

private theorem magnitudeComponents (word : Word) :
    magnitude word = fraction word + 2^52 * exponent word := by
  have pow : 2^63 = 2^52 * 2048 := by decide
  unfold magnitude exponent fraction
  rw [pow, ← Nat.mod_mul_right_div_self word.toNat (2^52) 2048,
    ← Nat.mod_mul_right_mod word.toNat (2^52) 2048]
  exact (Nat.mod_add_div _ _).symm

private theorem isNaN_eq (word : BitVec fpFormat64.width) :
    fpIsNaN fpFormat64 word = isNaN word := by
  unfold fpIsNaN isNaN
  change decide ((BitVec.ofNat fpFormat64.width (2047 * 2^52)).toNat < (fpAbs fpFormat64 word).toNat) = _
  rw [absNat]
  have cutoff : (BitVec.ofNat fpFormat64.width (2047 * 2^52)).toNat = 2047 * 2^52 := by decide
  rw [cutoff, magnitudeComponents]
  have exponentLimit : exponent word < 2048 := Nat.mod_lt _ (by decide)
  have fractionLimit : fraction word < 2^52 := Nat.mod_lt _ (by decide)
  by_cases isMax : exponent word = 2047
  · rw [isMax]
    by_cases isZero : fraction word = 0
    · rw [isZero]
      decide
    · have yes : 2047 * 2^52 < fraction word + 2^52 * 2047 := by omega
      simp [yes, isZero]
  · have no : ¬2047 * 2^52 < fraction word + 2^52 * exponent word := by omega
    simp [no, isMax]

private theorem absBits (word : BitVec fpFormat64.width) :
    fpAbs fpFormat64 word = word &&& 0x7fffffffffffffff := rfl

private theorem absBelow (product threshold : BitVec fpFormat64.width) :
    (fpCmp fpFormat64 false (fpAbs fpFormat64 product) threshold).1.n =
    (!fpIsNaN fpFormat64 product && !fpIsNaN fpFormat64 threshold &&
      !threshold.msb && fpAbs fpFormat64 product < fpAbs fpFormat64 threshold) := by
  let a := fpAbs fpFormat64 product
  let b := threshold
  have absA : fpAbs fpFormat64 a = a := by
    dsimp only [a]
    simp only [absBits, BitVec.and_assoc, BitVec.and_self]
  have signA : a.msb = false := by
    apply Bool.eq_false_iff.mpr
    intro high
    have lower : 2^63 ≤ a.toNat := BitVec.le_toNat_of_msb_true high
    have upper : a.toNat < 2^63 := by
      change (fpAbs fpFormat64 product).toNat < _
      rw [absNat]
      exact Nat.mod_lt _ (by decide)
    omega
  have nanA : fpIsNaN fpFormat64 a = fpIsNaN fpFormat64 product := by
    unfold fpIsNaN
    rw [absA]
  have noZeroLt (ha : fpIsZero fpFormat64 a = true) (hb : fpIsZero fpFormat64 b = true) :
      ¬ a < fpAbs fpFormat64 b := by
    unfold fpIsZero at ha hb
    rw [absA, beq_iff_eq] at ha
    rw [beq_iff_eq] at hb
    rw [ha, hb]
    decide
  have equalNoLt (h : a = b) : ¬ a < fpAbs fpFormat64 b := by
    rw [← h, absA]
    change ¬ a.toNat < a.toNat
    exact Nat.lt_irrefl _
  have eqNoLt (h : fpEq fpFormat64 a b = true) : ¬ a < fpAbs fpFormat64 b := by
    unfold fpEq at h
    have same := (Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2)
    rcases same with both | same
    · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp both
      exact noZeroLt ha hb
    · exact equalNoLt (beq_iff_eq.mp same)
  have ltA : fpLt fpFormat64 a b =
      (!fpIsNaN fpFormat64 a && !fpIsNaN fpFormat64 b &&
        !b.msb && a < fpAbs fpFormat64 b) := by
    unfold fpLt
    rw [signA, absA]
    cases signB : b.msb
    · by_cases both : (fpIsZero fpFormat64 a && fpIsZero fpFormat64 b) = true
      · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp both
        have no := noZeroLt ha hb
        simp [both,no]
      · have no : (fpIsZero fpFormat64 a && fpIsZero fpFormat64 b) = false := Bool.eq_false_iff.mpr both
        simp [no]
    · simp
  unfold fpCmp
  change (if fpIsNaN fpFormat64 a || fpIsNaN fpFormat64 b then _ else
    if fpEq fpFormat64 a b then _ else
    if fpLt fpFormat64 a b then _ else _ : PState).n = _
  rw [← nanA, ltA]
  change _ = (!fpIsNaN fpFormat64 a && !fpIsNaN fpFormat64 b && !b.msb && a < fpAbs fpFormat64 b)
  cases na : fpIsNaN fpFormat64 a <;> cases nb : fpIsNaN fpFormat64 b
  · by_cases equal : fpEq fpFormat64 a b = true
    · rw [if_pos equal]
      have no := eqNoLt equal
      simp [no]
    · rw [if_neg equal]
      let condition := !b.msb && decide (a < fpAbs fpFormat64 b)
      change (if condition then ({ n := true } : PState) else { c := true }).n = condition
      cases h : condition <;> rfl
  · simp
  · simp
  · simp

theorem compare_below (product threshold : Word) :
    (fpCmp fpFormat64 false (fpAbs fpFormat64 product) threshold).1.n = below product threshold := by
  rw [absBelow, isNaN_eq product, isNaN_eq threshold]
  have cmp : decide (fpAbs fpFormat64 product < fpAbs fpFormat64 threshold) =
      decide (magnitude product < magnitude threshold) := by
    change decide ((fpAbs fpFormat64 product).toNat < (fpAbs fpFormat64 threshold).toNat) = _
    rw [absNat, absNat]
  unfold below
  exact congrArg (fun result => !isNaN product && !isNaN threshold && !sign threshold && result) cmp

private theorem zeroComponents (word : Word) :
    isZero word = (exponent word == 0 && fraction word == 0) := by
  unfold isZero
  rw [magnitudeComponents]
  have both : fraction word + 2^52 * exponent word = 0 ↔ exponent word = 0 ∧ fraction word = 0 := by
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true]
  exact both

private theorem fp_unpacked_nan (word : BitVec fpFormat64.width)
    (nan : isNaN word = true) :
    fpFormat64.unpackFp word = .nan (signalingNaN word) := by
  obtain ⟨e,f⟩ : exponent word = 2047 ∧ fraction word ≠ 0 := by simpa [isNaN] using nan
  unfold FpFormat.unpackFp
  dsimp only
  rw [unpackRaw_eq word]
  change (if exponent word == 2047 then
    if fraction word == 0 then UnpackedFp.inf (sign word)
    else UnpackedFp.nan (((fraction word >>> 51) &&& 1) == 0)
    else _) = _
  have fracBound : fraction word < 2^52 := Nat.mod_lt _ (by decide)
  have bit : fraction word / 2^51 < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact fracBound
  have quiet : ((fraction word >>> 51) &&& 1 == 0) = decide (fraction word < 2^51) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.mod_eq_of_lt bit,
      beq_iff_eq, decide_eq_true_eq]
    rw [Nat.div_eq_zero_iff]
    simp
  simp [e,f,signalingNaN,nan]
  simpa only [Nat.and_one_is_mod] using quiet

private theorem fp_unpacked_infinity (word : BitVec fpFormat64.width)
    (infinite : isInfinity word = true) : fpFormat64.unpackFp word = .inf (sign word) := by
  obtain ⟨e,f⟩ : exponent word = 2047 ∧ fraction word = 0 := by simpa [isInfinity] using infinite
  unfold FpFormat.unpackFp
  dsimp only
  rw [unpackRaw_eq word, e, f]
  rfl

private theorem nonExceptional (word : Word) (nan : isNaN word = false)
    (infinite : isInfinity word = false) : exponent word ≠ 2047 := by
  intro e
  unfold isNaN at nan
  unfold isInfinity at infinite
  by_cases f : fraction word = 0
  · simp [e, f] at infinite
  · simp [e, f] at nan

private theorem arm_unpack (word : BitVec fpFormat64.width) :
    fpFormat64.unpackFp word =
      if isNaN word then .nan (signalingNaN word)
      else if isInfinity word then .inf (sign word)
      else if isZero word then .zero (sign word)
      else .finite (sign word) (significand word) (power word) := by
  cases nan : isNaN word
  · cases infinite : isInfinity word
    · have finite := nonExceptional word nan infinite
      cases zero : isZero word
      · have live : exponent word ≠ 0 ∨ fraction word ≠ 0 := by
          rw [zeroComponents] at zero
          by_cases e : exponent word = 0
          · right
            simpa [e] using zero
          · exact Or.inl e
        simpa only [nan, infinite, zero, Bool.false_eq_true, if_false] using finite_unpack word finite live
      · obtain ⟨e, f⟩ : exponent word = 0 ∧ fraction word = 0 := by
          simpa [zeroComponents] using zero
        simpa only [nan, infinite, zero, Bool.false_eq_true, if_false, if_true] using known_zero_unpack word e f
    · simpa only [nan, infinite, Bool.false_eq_true, if_false, if_true] using fp_unpacked_infinity word infinite
  · simpa only [nan, if_true] using fp_unpacked_nan word nan

set_option linter.unusedSimpArgs false in
theorem mul_value (a b : BitVec fpFormat64.width) :
    (fpMul fpFormat64 .RNE a b).1 = armProduct a b := by
  have signFalse (word : Word) (nan : isNaN word = false) : signalingNaN word = false := by
    simp [signalingNaN, nan]
  unfold fpMul processNaNs2 armProduct
  rw [arm_unpack a, arm_unpack b]
  cases an : isNaN a <;> cases bn : isNaN b
  · simp only [an, bn, signFalse a an, signFalse b bn, Bool.false_eq_true, if_false]
    unfold canonicalProduct
    simp only [an, bn, Bool.or_self, Bool.false_eq_true, if_false]
    cases ai : isInfinity a <;> cases bi : isInfinity b
    · have h := finite_mul_value a b (nonExceptional a an ai) (nonExceptional b bn bi)
      unfold fpMul processNaNs2 at h
      rw [arm_unpack a, arm_unpack b] at h
      simpa [an, bn, ai, bi] using h
    · have bz : isZero b = false := by
        have e : exponent b = 2047 := ((by simpa [isInfinity] using bi) : exponent b = 2047 ∧ fraction b = 0).1
        simp [zeroComponents, e]
      cases az : isZero a <;> simp [ai, bi, az, bz, fp_sign]
      all_goals first | exact pack_eq _ 2047 0 (by decide) (by decide) | rfl
    · have az : isZero a = false := by
        have e : exponent a = 2047 := ((by simpa [isInfinity] using ai) : exponent a = 2047 ∧ fraction a = 0).1
        simp [zeroComponents, e]
      cases bz : isZero b <;> simp [ai, bi, az, bz, fp_sign]
      all_goals first | exact pack_eq _ 2047 0 (by decide) (by decide) | rfl
    · have z (word : Word) (inf : isInfinity word = true) : isZero word = false := by
        have e : exponent word = 2047 := ((by simpa [isInfinity] using inf) : exponent word = 2047 ∧ fraction word = 0).1
        simp [zeroComponents, e]
      simp [ai, bi, z a ai, z b bi, fp_sign]
      exact pack_eq _ 2047 0 (by decide) (by decide)
  · cases bs : signalingNaN b <;>
      cases ai : isInfinity a <;> cases az : isZero a <;>
      simp [an, bn, signFalse a an, bs, ai, az] <;> rfl
  · cases aS : signalingNaN a <;>
      cases bi : isInfinity b <;> cases bz : isZero b <;>
      simp [an, bn, aS, signFalse b bn, bi, bz] <;> rfl
  · cases aS : signalingNaN a <;> cases bs : signalingNaN b <;>
      simp [an, bn, aS, bs] <;> rfl

end Libp2p.Decay.ARM64
