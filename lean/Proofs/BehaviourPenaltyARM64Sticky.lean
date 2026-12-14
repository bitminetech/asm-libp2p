import Proofs.BehaviourPenaltyARM64Dyadic

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

private theorem oddLog₂ (m : Nat) (nz : m ≠ 0) :
    (2*m+1).log2 = m.log2 + 1 := by
  have low := (Nat.le_log2 nz).1 (Nat.le_refl m.log2)
  have high := (Nat.log2_lt nz).1 (Nat.lt_succ_self m.log2)
  have pos : 2*m+1 ≠ 0 := by omega
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.log2_lt pos).2
    have raised : (m.log2+1).succ = m.log2.succ + 1 := by omega
    rw [raised, Nat.pow_succ]
    omega
  · apply (Nat.le_log2 pos).2
    rw [Nat.pow_succ]
    omega

private theorem oddDivide (m k : Nat) : (2*m + 1) / 2^(k+1) = m / 2^k := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, ← Nat.div_div_eq_div_mul,
    Nat.mul_comm 2 m, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide)]
  rw [show (1 : Nat) / 2 = 0 by decide, Nat.zero_add]

private theorem oddRemainder (m k : Nat) :
    (2*m + 1) % 2^(k+1) ≠ 0 := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2]
  intro zero
  have small := congrArg (· % 2) zero
  change ((2*m+1) % (2 * 2^k)) % 2 = 0 at small
  rw [Nat.mod_mul_right_mod] at small
  omega

private theorem odd_shift_guards (m size k : Nat) (positive : 0 < k) (within : k ≤ size) :
    rshiftWithRoundSticky size m k true =
      rshiftWithRoundSticky (size + 1) (2*m+1) (k+1) false := by
  unfold rshiftWithRoundSticky
  rw [if_neg (by omega), if_neg (show ¬ k+1 > size+1 by omega)]
  have shift : k + 1 - 1 = (k - 1) + 1 := by omega
  have quotient : (2*m+1) >>> (k+1) = m >>> k := by
    simpa only [Nat.shiftRight_eq_div_pow] using oddDivide m k
  have guard : (2*m+1) >>> (k+1-1) = m >>> (k-1) := by
    rw [shift]
    simpa only [Nat.shiftRight_eq_div_pow] using oddDivide m (k-1)
  have sticky : (2*m+1) &&& ((1 <<< (k+1-1)) - 1) ≠ 0 := by
    rw [shift, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
    exact oddRemainder m (k-1)
  rw [quotient, guard]
  have flag : ((2*m+1) &&& ((1 <<< (k+1-1)) - 1) != 0) = true := by
    simp only [bne_iff_ne]
    exact sticky
  simp only [flag, Bool.or_true, Bool.or_false]

private theorem sticky_limit (m : Nat) (base : Int) (valid : -1074 ≤ base)
    (fresh : 52 < m.log2) :
    let q := max (-1074) (base + Int.ofNat m.log2 - 52)
    0 < (q-base).toNat ∧ (q-base).toNat ≤ m.log2+2 := by
  have norm : base ≤ base + Int.ofNat m.log2 - 52 := by
    change base ≤ base + (m.log2 : Int) - 52
    omega
  have nonTiny : -1074 ≤ base + Int.ofNat m.log2 - 52 := Int.le_trans valid norm
  simp only [Int.max_eq_right nonTiny]
  change 0 < (base + (m.log2 : Int) - 52 - base).toNat ∧
    (base + (m.log2 : Int) - 52 - base).toNat ≤ m.log2 + 2
  omega

theorem expand_sticky (negative : Bool) (m : Nat) (base : Int) (large : 52 < m.log2)
    (valid : -1074 ≤ base) :
    roundDyadic fpFormat64 .RNE negative m base true =
      roundDyadic fpFormat64 .RNE negative (2*m+1) (base-1) false := by
  have nz : m ≠ 0 := by intro h; simp [h] at large
  have nzOdd : 2*m+1 ≠ 0 := by omega
  have logEq := oddLog₂ m nz
  let top := base + Int.ofNat m.log2 - 52
  let topOdd := base - 1 + Int.ofNat (2*m+1).log2 - 52
  have sameTop : topOdd = top := by
    change base - 1 + ((2*m+1).log2 : Int) - 52 = base + (m.log2 : Int) - 52
    rw [logEq]
    omega
  let q := if top < -1074 then -1074 else top
  have qEq : q = max (-1074) top := by
    dsimp [q]
    split
    · exact (Int.max_eq_left (by omega)).symm
    · exact (Int.max_eq_right (by omega)).symm
  have shiftPos : 0 < (q-base).toNat := qEq ▸ (sticky_limit m base valid large).1
  have shiftFit : (q-base).toNat ≤ m.log2+2 := qEq ▸ (sticky_limit m base valid large).2
  have shift : ((q - (base-1)).toNat) = (q-base).toNat+1 := by omega
  have fromShift : (-(base-q)).toNat = (q-base).toNat := by omega
  have intoShift : (-(base-1-q)).toNat = ((q-(base-1)).toNat) := by omega
  have width : (2*m+1).log2 + 1 + 1 = (m.log2+1+1)+1 := by rw [logEq]
  have sameParts := odd_shift_guards m (m.log2+1+1) (q-base).toNat shiftPos shiftFit
  have norm1 : base + Int.ofNat (m.log2 + 1) - Int.ofNat 53 = top := by
    change base + ((m.log2 + 1 : Nat) : Int) - 53 = base + (m.log2 : Int) - 52
    omega
  have norm2 : base - 1 + Int.ofNat ((2*m+1).log2 + 1) - Int.ofNat 53 = top := by
    rw [← sameTop]
    change base - 1 + (((2*m+1).log2 + 1 : Nat) : Int) - 53 =
      base - 1 + ((2*m+1).log2 : Int) - 52
    omega
  have height : fpFormat64.fracBits + 1 = 53 := rfl
  have minExp : fpFormat64.minExp2 = -1074 := rfl
  have negFirst : ¬ base - q ≥ 0 := by omega
  have negSecond : ¬ base - 1 - q ≥ 0 := by omega
  have roll : (if decide (top < -1074) then -1074 else top) = q := by simp [q]
  unfold roundDyadic
  simp only [beq_iff_eq, nz, nzOdd, Bool.not_true, Bool.not_false, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, if_false, height, minExp, norm1, norm2, roll,
    if_neg negFirst, if_neg negSecond, fromShift, intoShift, shift, width, sameParts]

end Libp2p.BehaviourPenalty.ARM64
