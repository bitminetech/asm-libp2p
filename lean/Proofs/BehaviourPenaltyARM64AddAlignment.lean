import Proofs.BehaviourPenaltyARM64Dyadic

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def signedCoeff (s : Bool) (n : Nat) : Int := if s then -(n : Int) else (n : Int)

theorem signedCoeff_add (s : Bool) (a b : Nat) :
    signedCoeff s a + signedCoeff s b = signedCoeff s (a+b) := by
  cases s <;> simp [signedCoeff] <;> omega

theorem signedCoeff_sub (s : Bool) (a b : Nat) (h : b ≤ a) :
    signedCoeff s a + signedCoeff (!s) b = signedCoeff s (a-b) := by
  cases s <;> simp [signedCoeff] <;> omega

theorem signedCoeff_mul (s : Bool) (a b : Nat) :
    signedCoeff s (a*b) = signedCoeff s a * (b : Int) := by
  cases s <;> simp [signedCoeff, Int.neg_mul]

theorem coefficient_sign {s : Bool} {n : Nat} (nz : n ≠ 0) :
    decide (signedCoeff s n < 0) = s := by
  cases s <;> simp [signedCoeff] <;> omega

theorem coefficient_abs (s : Bool) (n : Nat) : (signedCoeff s n).natAbs = n := by
  cases s <;> simp [signedCoeff]

private theorem exactAligned (a b : Nat) (s t : Bool) (scale : Nat) (an : 0 < a) (bn : 0 < b) :
    let power := (scale : Int) - 1074
    let actual :=
      if s == t then roundDyadic fpFormat64 .RNE s (a+b) power false
      else if a == b then (fpFormat64.packZero false, 0#32)
      else if a > b then roundDyadic fpFormat64 .RNE s (a-b) power false
      else roundDyadic fpFormat64 .RNE t (b-a) power false
    let total := signedCoeff s (a*2^scale) + signedCoeff t (b*2^scale)
    let expected := roundUnits (total < 0) total.natAbs
    BitVec.ofNat 64 actual.1 = expected.1 ∧ actual.2 = roundFlags expected.2 := by
  let power := (scale : Int) - 1074
  let total := signedCoeff s (a*2^scale) + signedCoeff t (b*2^scale)
  have finished (sgn : Bool) (m : Nat) (mz : m ≠ 0) (sum : total = signedCoeff sgn (m * 2^scale)) :
      let final := roundDyadic fpFormat64 .RNE sgn m power false
      let expected := roundUnits (total < 0) total.natAbs
      BitVec.ofNat 64 final.1 = expected.1 ∧ final.2 = roundFlags expected.2 := by
    have nz : m * 2^scale ≠ 0 := Nat.mul_ne_zero mz (Nat.ne_of_gt (Nat.two_pow_pos _))
    rw [sum, coefficient_sign nz, coefficient_abs]
    exact roundDyadic_exactUnits sgn m scale
  by_cases same : s = t
  · subst t
    have extended : total = signedCoeff s ((a+b) * 2^scale) := by
      dsimp [total]
      rw [signedCoeff_add, Nat.add_mul]
    simp only [beq_self_eq_true, if_true]
    exact finished s (a+b) (by omega) extended
  · have sOpp : t = !s := by cases s <;> cases t <;> first | rfl | exact False.elim (same rfl)
    have tOpp : s = !t := by cases s <;> cases t <;> first | rfl | exact False.elim (same rfl)
    have unequal : (s == t) = false := beq_eq_false_iff_ne.mpr same
    by_cases equal : a = b
    · subst b
      have zero : total = 0 := by
        dsimp [total]
        rw [sOpp]
        cases s <;> simp only [signedCoeff, if_true, if_false, Bool.not_false, Bool.not_true,
          Bool.false_eq_true] <;> omega
      simp only [unequal, Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
      change BitVec.ofNat 64 (fpFormat64.packZero false) = (roundUnits (total < 0) total.natAbs).1 ∧
        0#32 = roundFlags (roundUnits (total < 0) total.natAbs).2
      rw [zero]
      decide +kernel
    · have different : (a == b) = false := beq_eq_false_iff_ne.mpr equal
      simp only [unequal, different, Bool.false_eq_true, if_false]
      by_cases greater : b < a
      · rw [if_pos greater]
        have extended : total = signedCoeff s ((a-b) * 2^scale) := by
          dsimp [total]
          rw [sOpp, signedCoeff_sub _ _ _ (Nat.mul_le_mul_right _ (Nat.le_of_lt greater)),
            Nat.sub_mul]
        exact finished s (a-b) (by omega) extended
      · have lesser : a < b := by omega
        rw [if_neg greater]
        have extended : total = signedCoeff t ((b-a) * 2^scale) := by
          dsimp [total]
          rw [Int.add_comm, tOpp, signedCoeff_sub _ _ _ (Nat.mul_le_mul_right _ (Nat.le_of_lt lesser)),
            Nat.sub_mul]
        exact finished t (b-a) (by omega) extended

theorem addDyadic_close_ordered (a b : Nat) (s t : Bool) (k l : Nat)
    (an : 0 < a) (bn : 0 < b) (order : l ≤ k) (near : k - l ≤ 110) :
    let actual := addFiniteDyadic fpFormat64 .RNE s a ((k : Int) - 1074) t b ((l : Int) - 1074)
    let total := signedCoeff s (a*2^k) + signedCoeff t (b*2^l)
    let expected := roundUnits (total < 0) total.natAbs
    BitVec.ofNat 64 actual.1 = expected.1 ∧ actual.2 = roundFlags expected.2 := by
  let lower := (l : Int) - 1074
  let upper := (k : Int) - 1074
  have order' : lower ≤ upper := by dsimp [lower, upper]; omega
  have shift : (upper - lower).toNat = k - l := by dsimp [lower, upper]; omega
  let aligned := a <<< (k - l)
  have aPos : 0 < aligned := by
    dsimp [aligned]
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos an (Nat.two_pow_pos _)
  have prepared := exactAligned aligned b s t l aPos bn
  have recombine : aligned * 2^l = a * 2^k := by
    dsimp [aligned]
    rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel order]
  change _ = _ ∧ _ = _
  rw [← recombine]
  have selected : addFiniteDyadic fpFormat64 .RNE s a upper t b lower =
      if s == t then roundDyadic fpFormat64 .RNE s (aligned+b) lower false
      else if aligned == b then (fpFormat64.packZero false, 0#32)
      else if aligned > b then roundDyadic fpFormat64 .RNE s (aligned-b) lower false
      else roundDyadic fpFormat64 .RNE t (b-aligned) lower false := by
    unfold addFiniteDyadic
    simp only [if_pos order', shift]
    have width : 2 * fpFormat64.fracBits + 6 = 110 := rfl
    simp only [width, if_pos near, Bool.not_false, if_true]
    rfl
  change BitVec.ofNat 64 (addFiniteDyadic fpFormat64 .RNE s a upper t b lower).1 = _ ∧
    (addFiniteDyadic fpFormat64 .RNE s a upper t b lower).2 = _
  rw [selected]
  exact prepared

end Libp2p.BehaviourPenalty.ARM64
