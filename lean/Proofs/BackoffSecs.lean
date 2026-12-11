import Models.BackoffSecs

namespace Libp2p.BackoffSecs

theorem reciprocal_identity : 125 * reciprocal = reciprocalScale + 19 := by
  decide +kernel

/-- The reciprocal has a conservative rounding error bound over every
61-bit reduced integer. -/
theorem reciprocal_division (n : Nat) (bound : n < 2 ^ 61) :
    n * reciprocal / reciprocalScale = n / 125 := by
  let q := n / 125
  let r := n % 125
  have qr : 125 * q + r = n := Nat.div_add_mod n 125
  have remainder : r < 125 := Nat.mod_lt _ (by decide)
  have identity : 125 * reciprocal = reciprocalScale + 19 := reciprocal_identity
  have product : n * reciprocal = q * reciprocalScale + (q * 19 + r * reciprocal) := by
    rw [← qr, Nat.add_mul, Nat.mul_comm 125 q, Nat.mul_assoc, identity, Nat.mul_add, Nat.add_assoc]
  have small : q * 19 + r * reciprocal < reciprocalScale := by
    change n < 2305843009213693952 at bound
    change q * 19 + r * 2361183241434822607 < 295147905179352825856
    omega
  rw [product, Nat.add_comm]
  calc
    (q * 19 + r * reciprocal + q * reciprocalScale) / reciprocalScale =
        (q * 19 + r * reciprocal) / reciprocalScale + q :=
      by rw [Nat.mul_comm q reciprocalScale]; exact Nat.add_mul_div_left _ _ (by decide : 0 < reciprocalScale)
    _ = q := by rw [Nat.div_eq_of_lt small, Nat.zero_add]

theorem quotient_exact (n : Nat) (admissible : n < 2 ^ 64) :
    quotient n = n / 1000 := by
  unfold quotient
  rw [reciprocal_division]
  · rw [Nat.div_div_eq_div_mul]
  · change n < 18446744073709551616 at admissible
    omega

theorem rounds_up (n : Nat) (admissible : n < 2 ^ 64) :
    rounded n = seconds n := by
  unfold rounded seconds
  rw [quotient_exact n admissible]
  change n / 1000 + (if 1000 * (n / 1000) = n then 0 else 1) = (n + 999) / 1000
  split <;> omega

theorem result_fits (n : Nat) (admissible : n < 2 ^ 64) : seconds n < 2 ^ 64 := by
  unfold seconds
  change n < 18446744073709551616 at admissible
  change (n + 999) / 1000 < 18446744073709551616
  omega

theorem original_agrees_when_sum_fits (n : Nat) (fits : n + 999 < 2 ^ 64) :
    (((BitVec.ofNat 64 n) + 999#64) / 1000#64).toNat = seconds n := by
  have small : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fits
  simp only [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  change ((n + 999) % 18446744073709551616) / 1000 = seconds n
  rw [Nat.mod_eq_of_lt fits]
  rfl

/-- The reduced input and reciprocal multiply fit a 128-bit word. The
subsequent scaled quotient and its product by 1000 fit unsigned 64-bit words. -/
theorem arithmetic_bounds (n : Nat) (admissible : n < 2 ^ 64) :
    (n / 8) * reciprocal < 2 ^ 128 ∧ 1000 * quotient n ≤ n ∧ quotient n + 1 < 2 ^ 64 := by
  rw [quotient_exact n admissible]
  change n < 18446744073709551616 at admissible
  change (n / 8) * 2361183241434822607 < 340282366920938463463374607431768211456 ∧
    1000 * (n / 1000) ≤ n ∧ n / 1000 + 1 < 18446744073709551616
  omega

theorem high_product_quotient (n : Nat) :
    (((n / 8) * reciprocal) / 2 ^ 64) / 16 = quotient n := by
  rw [Nat.div_div_eq_div_mul]
  rfl

/-- Shared arithmetic projection for the exact three machine products. -/
theorem highProduct_value (a b : BitVec 64) :
    (highProduct a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have productFits : a.toNat * b.toNat < 2 ^ 128 := by
    have aBound := a.isLt
    have bBound := b.isLt
    have first := Nat.mul_le_mul_right b.toNat (Nat.le_of_lt aBound)
    have second := Nat.mul_lt_mul_of_pos_left bBound (by decide : 0 < 2 ^ 64)
    have maxWidth : (2 ^ 64 : Nat) * 2 ^ 64 = 2 ^ 128 := by decide
    exact maxWidth ▸ Nat.lt_of_le_of_lt first second
  have highFits : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).2
    exact productFits
  unfold highProduct
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.zeroExtend,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans a.isLt (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide : 2 ^ 64 < 2 ^ 128)),
    Nat.mod_eq_of_lt productFits, Nat.mod_eq_of_lt highFits]

theorem quotientWord_value (n : BitVec 64) : (quotientWord n).toNat = n.toNat / 1000 := by
  unfold quotientWord
  rw [BitVec.toNat_ushiftRight, highProduct_value, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
  change (((n.toNat >>> 3) * (reciprocal % (2 ^ 64))) / (2 ^ 64)) >>> 4 = n.toNat / 1000
  rw [Nat.mod_eq_of_lt (by decide : reciprocal < 2 ^ 64)]
  simp only [Nat.shiftRight_eq_div_pow]
  change (((n.toNat / 8) * reciprocal) / 2 ^ 64) / 16 = n.toNat / 1000
  rw [high_product_quotient, quotient_exact _ n.isLt]

theorem roundedWord_reference (n : BitVec 64) : (roundedWord n).toNat = seconds n.toNat := by
  have bounds := arithmetic_bounds n.toNat n.isLt
  have divide := quotient_exact n.toNat n.isLt
  rw [divide] at bounds
  have qValue := quotientWord_value n
  have product : (quotientWord n * 1000#64).toNat = 1000 * (n.toNat / 1000) := by
    rw [BitVec.toNat_mul, qValue]
    change ((n.toNat / 1000) * 1000) % 2 ^ 64 = _
    rw [Nat.mul_comm, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounds.2.1 n.isLt)]
  change (quotientWord n + (if quotientWord n * 1000#64 = n then 0#64 else 1#64)).toNat = _
  by_cases exactSeconds : 1000 * (n.toNat / 1000) = n.toNat
  · have same : quotientWord n * 1000#64 = n := BitVec.eq_of_toNat_eq (product.trans exactSeconds)
    rw [if_pos same, BitVec.add_zero, qValue]
    unfold seconds
    omega
  · have different : quotientWord n * 1000#64 ≠ n := by
      intro equal
      exact exactSeconds (product.symm.trans (congrArg BitVec.toNat equal))
    rw [if_neg different, BitVec.toNat_add, qValue]
    change (n.toNat / 1000 + 1) % 2 ^ 64 = seconds n.toNat
    rw [Nat.mod_eq_of_lt bounds.2.2]
    unfold seconds
    omega

end Libp2p.BackoffSecs
