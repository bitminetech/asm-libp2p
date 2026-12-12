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

end Libp2p.Decay.ARM64
