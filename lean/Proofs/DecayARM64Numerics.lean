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

end Libp2p.Decay.ARM64
