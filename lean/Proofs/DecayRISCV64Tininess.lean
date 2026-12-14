import Proofs.DecayRISCV64Numerics
import Proofs.DecayRISCV64Shift

namespace Libp2p.Decay.RISCV64

private theorem half_power (distance : Nat) (positive : 0 < distance) :
    2^distance = 2^(distance - 1) * 2 := by
  rw [← Nat.pow_succ, show (distance - 1).succ = distance by omega]

theorem half_quantum_integer (coefficient distance : Nat) (positive : 0 < distance)
    (retained : coefficient / 2^distance = 2^52 - 1)
    (guard : 2^(distance - 1) ≤ coefficient % 2^distance) :
    coefficient / 2^(distance - 1) = 2^53 - 1 := by
  let half := 2^(distance - 1)
  have halfPos : 0 < half := Nat.two_pow_pos _
  have power := half_power distance positive
  let remainder := coefficient % (half * 2)
  rw [power] at retained guard
  have less : remainder < half * 2 := Nat.mod_lt _ (Nat.mul_pos halfPos (by decide))
  have remQuotient : remainder / half = 1 := by
    have upper : remainder / half < 2 := Nat.div_lt_of_lt_mul less
    have lower : 1 ≤ remainder / half := by
      rw [Nat.le_div_iff_mul_le halfPos, Nat.one_mul]
      exact guard
    omega
  have upperHalf : coefficient / half / 2 = 2^52 - 1 := by
    rw [Nat.div_div_eq_div_mul]
    exact retained
  have lsb : coefficient / half % 2 = 1 := by
    rw [← Nat.mod_mul_right_div_self]
    exact remQuotient
  have division := Nat.div_add_mod (coefficient / half) 2
  change coefficient / half = 2^53 - 1
  omega

private theorem round_odd (coefficient distance : Nat) (positive : 0 < distance)
    (odd : coefficient / 2^distance % 2 = 1) :
    (round coefficient (Int.ofNat distance)).1 =
      coefficient / 2^distance +
        if 2^(distance - 1) ≤ coefficient % 2^distance then 1 else 0 := by
  have eq := round_guard_sticky coefficient distance positive
  have zero : ((coefficient / 2^distance) % 2 == 1) = true := beq_iff_eq.mpr odd
  simp only [zero, Bool.or_true, Bool.and_true] at eq
  simpa only [decide_eq_true_eq] using (congrArg Prod.fst eq).symm

/-- When binary64 rounding carries a subnormal to the minimum normal, increasing
the precision by one bit yields an odd retained coefficient. Its nearest-even carry
is then decided exactly by the bit below the original guard. -/
theorem subnormal_carry_tininess (coefficient distance : Nat) (positive : 0 < distance)
    (retained : coefficient / 2^distance = 2^52 - 1)
    (guard : 2^(distance - 1) ≤ coefficient % 2^distance) :
    (round coefficient (Int.ofNat (distance - 1))).1 < 2^53 ↔
      distance = 1 ∨ ¬ (2^(distance - 2) ≤ coefficient % 2^(distance - 1)) := by
  have wider := half_quantum_integer coefficient distance positive retained guard
  by_cases minimum : distance = 1
  · subst distance
    have value : coefficient = 2^53 - 1 := by simpa using wider
    simp [round, value]
  · have longer : 0 < distance - 1 := by omega
    have odd : coefficient / 2^(distance - 1) % 2 = 1 := by rw [wider]
    have half : distance - 1 - 1 = distance - 2 := by omega
    rw [round_odd coefficient (distance - 1) longer odd, wider, half]
    by_cases next : 2^(distance - 2) ≤ coefficient % 2^(distance - 1) <;>
      simp [minimum, next]

theorem rounding_next_is_tiny (high low : Word) (distance : Nat)
    (positive : 0 < distance) (bound : distance ≤ 128)
    (retained : (high ++ low).toNat / 2^distance = 2^52 - 1)
    (guard : (exactShift high low distance).guard = true) :
    (round (high ++ low).toNat (Int.ofNat (distance - 1))).1 < 2^53 ↔
      (exactShift high low distance).next = false := by
  rw [guard_value high low distance positive bound] at guard
  rw [subnormal_carry_tininess _ _ positive retained (of_decide_eq_true guard),
    next_value high low distance positive bound]
  by_cases minimum : distance = 1 <;> simp [minimum]

end Libp2p.Decay.RISCV64
