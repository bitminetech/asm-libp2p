import Proofs.BehaviourPenaltyX86_64AddRound
import Proofs.BehaviourPenaltyARM64Far

namespace Libp2p.BehaviourPenalty.X86_64

open X86.SoftFloat
open Libp2p.BehaviourPenalty.ARM64 (signedCoeff signedCoeff_add signedCoeff_sub signedCoeff_mul
  coefficient_sign coefficient_abs neighborhood)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def sumAt (v : Int) (scale : Nat) : Word × BitVec 32 :=
  if v == 0 then (0, 0) else
    roundPack binary64 0 (v < 0) v.natAbs ((scale : Int) - 1074)

private theorem exact_sum (v : Int) (scale : Nat) :
    let exact := v * ((2^scale : Nat) : Int)
    let rounded := roundUnits (exact < 0) exact.natAbs
    sumAt v scale = (rounded.1, x86RoundFlags rounded.2) := by
  unfold sumAt
  by_cases zero : v = 0
  · subst v
    simp only [Int.zero_mul, beq_self_eq_true, if_true]
    decide +kernel
  · have pos : (0 : Int) < ((2^scale : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos scale
    have signs : decide (v * ((2^scale : Nat) : Int) < 0) = decide (v < 0) := by
      rw [decide_eq_decide]
      constructor
      · intro negative
        apply Classical.byContradiction
        intro notNegative
        exact (Int.not_lt.mpr (Int.mul_nonneg (Int.le_of_not_gt notNegative) (Int.le_of_lt pos))) negative
      · intro negative
        have prod : 0 < (-v) * ((2^scale : Nat) : Int) := Int.mul_pos (by omega) pos
        rw [Int.neg_mul] at prod
        omega
    have magnitude : (v * ((2^scale : Nat) : Int)).natAbs = v.natAbs * 2^scale := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have nz : v.natAbs ≠ 0 := fun h => zero (Int.natAbs_eq_zero.mp h)
    simp only [beq_iff_eq, if_neg zero, signs, magnitude]
    exact Prod.ext (roundPack_exact_units _ _ _ nz).1 (roundPack_exact_units _ _ _ nz).2

theorem align_close (s t : Bool) (a b k l : Nat) (ord : l ≤ k) :
    let rounded := roundUnits
      (signedCoeff s (a*2^k) + signedCoeff t (b*2^l) < 0)
      (signedCoeff s (a*2^k) + signedCoeff t (b*2^l)).natAbs
    sumAt (signedCoeff s (a <<< (k-l)) + signedCoeff t b) l =
      (rounded.1, x86RoundFlags rounded.2) := by
  have exact : (signedCoeff s (a <<< (k-l)) + signedCoeff t b) * ((2^l : Nat) : Int) =
      signedCoeff s (a*2^k) + signedCoeff t (b*2^l) := by
    rw [Int.add_mul, ← signedCoeff_mul, ← signedCoeff_mul, Nat.shiftLeft_eq, Nat.mul_assoc,
      ← Nat.pow_add, Nat.sub_add_cancel ord]
  have r := exact_sum (signedCoeff s (a <<< (k-l)) + signedCoeff t b) l
  dsimp only at r ⊢
  rw [← exact]
  exact r

private theorem signed_dominant (s t : Bool) (a b : Nat) (less : b ≤ a) :
    signedCoeff s a + signedCoeff t b = signedCoeff s (if s = t then a+b else a-b) := by
  by_cases same : s = t
  · subst t
    rw [if_pos rfl, signedCoeff_add]
  · have opposite : t = !s := by cases s <;> cases t <;> simp_all
    rw [if_neg same, opposite, signedCoeff_sub _ _ _ less]

theorem align_far (s t : Bool) (a b k l : Nat) (shift : l + 55 < k)
    (lower : 2^52 ≤ a) (upper : a < 2^53) (small : b < 2^53) (positive : 0 < b)
    (finite : k < 2046) :
    let rounded := roundUnits
      (signedCoeff s (a*2^k) + signedCoeff t (b*2^l) < 0)
      (signedCoeff s (a*2^k) + signedCoeff t (b*2^l)).natAbs
    sumAt (signedCoeff s (a <<< 3) + signedCoeff t 1) (k-3) =
      (rounded.1, x86RoundFlags rounded.2) := by
  let A := a*2^k
  let tail := b*2^l
  let surrogate := 2^(k-3)
  have strong : (2^53 : Nat) ≤ 2^(k-l-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have tiny : 4*tail < 2^k := by
    have scale : k = 2 + (k-l-2) + l := by omega
    have lt := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le small strong)
      (Nat.two_pow_pos l)
    unfold tail
    conv => rhs; rw [scale, Nat.pow_add, Nat.pow_add]
    change 4*(b*2^l) < 4*2^(k-l-2)*2^l
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lt (by decide)
  have surTiny : 4*surrogate < 2^k := by
    have index : k = 3+(k-3) := by omega
    conv => rhs; rw [index, Nat.pow_add]
    change 4*surrogate < 8*surrogate
    have p : 0 < surrogate := Nat.two_pow_pos _
    omega
  have lo : (2^k : Nat) ≤ A := by
    have bound := Nat.mul_le_mul_right (2^k) (show 1 ≤ a by omega)
    simpa [A] using bound
  have tl : tail < A := by omega
  have sl : surrogate < A := by omega
  have tp : 0 < tail := Nat.mul_pos positive (Nat.two_pow_pos _)
  have sp : 0 < surrogate := Nat.two_pow_pos _
  have trueSum := signed_dominant s t A tail (Nat.le_of_lt tl)
  have substitute (z : Nat) : (if s = t then A+z else A-z) =
      (if s != t then A-z else A+z) := by
    by_cases eq : s = t <;> simp [eq]
  have compiled := exact_sum (signedCoeff s (a <<< 3) + signedCoeff t 1) (k-3)
  have pow : (3 : Nat)+(k-3) = k := by omega
  have padded : (a <<< 3)*2^(k-3) = A := by
    rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, pow]
  have algSum : (signedCoeff s (a <<< 3) + signedCoeff t 1)*((2^(k-3) : Nat) : Int) =
      signedCoeff s A + signedCoeff t surrogate := by
    rw [Int.add_mul, ← signedCoeff_mul, ← signedCoeff_mul, padded, Nat.one_mul]
  have surSum := signed_dominant s t A surrogate (Nat.le_of_lt sl)
  rw [substitute] at trueSum surSum
  have tn : (if s != t then A-tail else A+tail) ≠ 0 := by split <;> omega
  have sn : (if s != t then A-surrogate else A+surrogate) ≠ 0 := by split <;> omega
  have fref := neighborhood s (s != t) a k tail lower upper tp tiny finite
  have sref := neighborhood s (s != t) a k surrogate lower upper sp surTiny finite
  dsimp only at compiled ⊢
  change _ = ((roundUnits (signedCoeff s A + signedCoeff t tail < 0)
    (signedCoeff s A + signedCoeff t tail).natAbs).1, x86RoundFlags _)
  rw [trueSum, coefficient_sign tn, coefficient_abs, fref]
  rw [algSum, surSum, coefficient_sign sn, coefficient_abs, sref] at compiled
  exact compiled

end Libp2p.BehaviourPenalty.X86_64
