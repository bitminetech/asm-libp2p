import Proofs.BehaviourPenaltyRISCV64AlignPath

namespace Libp2p.BehaviourPenalty.RISCV64

def counterMagnitude (old : Word) : Word := (old <<< (1 : Nat)) >>> (1 : Nat)

def counterExponent (old : Word) : Word := counterMagnitude old >>> (52 : Nat)

def fractionTop (old : Word) : Word := counterMagnitude old <<< (12 : Nat)

def specialValue (old : Word) : Word :=
  if fractionTop old = 0 then old else 0x7ff8000000000000

def specialFlags (old : Word) : Word :=
  if fractionTop old ≠ 0 ∧ fractionTop old >>> (63 : Nat) = 0 then 16 else 0

private theorem clearTop (x : Word) (k : Nat) (hk : k ≤ 64) :
    ((x <<< k) >>> k).toNat = x.toNat % 2^(64-k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have factor : 2^64 = 2^(64-k) * 2^k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hk]
  rw [factor, Nat.mul_mod_mul_right, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]

theorem magnitude_nat (old : Word) :
    (counterMagnitude old).toNat = old.toNat % 2^63 := clearTop old 1 (by decide)

theorem exponent_word (old : Word) :
    (counterExponent old).toNat = exponent old := by
  unfold counterExponent exponent
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, magnitude_nat]
  exact Nat.mod_mul_right_div_self old.toNat (2^52) 2048

theorem fraction_word (old : Word) :
    ((counterMagnitude old <<< (12 : Nat)) >>> (12 : Nat)).toNat = fraction old := by
  rw [clearTop _ 12 (by decide), magnitude_nat]
  unfold fraction
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^52 ∣ 2^63)]

theorem fractionTop_zero (old : Word) : fractionTop old = 0 ↔ fraction old = 0 := by
  rw [← fraction_word old]
  constructor
  · intro h
    change counterMagnitude old <<< (12 : Nat) = 0 at h
    rw [h]
    rfl
  · unfold fractionTop
    intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h
    have bound : (counterMagnitude old <<< (12 : Nat)).toNat < 2^12 :=
      ((Nat.div_eq_zero_iff).1 h).resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq] at bound ⊢
    have eq : 2^64 = 2^52 * 2^12 := by decide
    rw [eq, Nat.mul_mod_mul_right] at bound ⊢
    change _ = 0
    omega

theorem fractionTop_quiet (old : Word) :
    fractionTop old >>> (63 : Nat) = 0 ↔ fraction old < 2^51 := by
  have fractionTopNat : (fractionTop old).toNat = fraction old * 2^12 := by
    unfold fractionTop fraction
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, magnitude_nat]
    have eq : 2^64 = 2^52 * 2^12 := by decide
    rw [eq, Nat.mul_mod_mul_right, Nat.mod_mod_of_dvd _ (by decide : 2^52 ∣ 2^63)]
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, fractionTopNat]
  change fraction old * 4096 / (2^63) = 0 ↔ fraction old < 2^51
  omega

end Libp2p.BehaviourPenalty.RISCV64
