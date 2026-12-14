import Proofs.BehaviourPenaltyARM64Far

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

def coefficient (w : Word) : Nat :=
  if exponent w = 0 then fraction w else 2^52 + fraction w

def scale (w : Word) : Nat := exponent w - 1

theorem coefficient_lt (w : Word) : coefficient w < 2^53 := by
  have frac : fraction w < 2^52 := Nat.mod_lt _ (by decide)
  unfold coefficient
  split <;> omega

theorem coefficient_normal (w : Word) (live : exponent w ≠ 0) :
    2^52 ≤ coefficient w := by simp [coefficient, live]

private theorem finite_scale (w : Word) (finite : exponent w ≠ 2047) : scale w < 2046 := by
  have bound : exponent w < 2048 := Nat.mod_lt _ (by decide)
  unfold scale
  omega

private theorem units_coefficient (w : Word) : units w = coefficient w * 2^(scale w) := rfl

private theorem unpackRaw_eq (word : Word) :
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

private theorem finite_unpack (word : Word) (finite : exponent word ≠ 2047)
    (live : coefficient word ≠ 0) :
    fpFormat64.unpackFp word = .finite (sign word) (coefficient word) ((scale word : Int) - 1074) := by
  have notzero : ¬ (exponent word = 0 ∧ fraction word = 0) := by
    intro h
    apply live
    simp [coefficient, h.1, h.2]
  unfold FpFormat.unpackFp
  dsimp only
  erw [unpackRaw_eq word]
  rw [show fpFormat64.maxExp = 2047 by decide]
  simp only [beq_iff_eq, Bool.and_eq_true, finite, notzero, if_false]
  unfold FpFormat.unpackFinite coefficient scale
  erw [unpackRaw_eq word]
  by_cases subnormal : exponent word = 0
  · simp only [subnormal]
    rfl
  · simp only [beq_iff_eq, if_neg subnormal]
    have frac : fraction word < 2^52 := Nat.mod_lt _ (by decide)
    have bits : (2^52 ||| fraction word) = 2^52 + fraction word :=
      (Nat.two_pow_add_eq_or_of_lt frac 1).symm
    change (UnpackedFp.finite _ (2^52 ||| fraction word) _) = _
    rw [bits]
    congr 1
    change (exponent word : Int) - 1023 - 52 =
      ((exponent word - 1 : Nat) : Int) - 1074
    omega

private theorem zero_unpack (word : Word) (hz : coefficient word = 0) :
    fpFormat64.unpackFp word = .zero (sign word) := by
  have both : exponent word = 0 ∧ fraction word = 0 := by
    unfold coefficient at hz
    split at hz <;> omega
  unfold FpFormat.unpackFp
  dsimp only
  erw [unpackRaw_eq word, both.1, both.2]
  rfl

private theorem nan_unpack (word : Word) (exp : exponent word = 2047) (live : fraction word ≠ 0) :
    fpFormat64.unpackFp word = .nan (isSignaling word) := by
  unfold FpFormat.unpackFp isSignaling isNaN
  dsimp only
  erw [unpackRaw_eq word, exp]
  rw [show fpFormat64.maxExp = 2047 by decide]
  simp only [beq_iff_eq, live, if_false, if_true]
  congr 1
  have fracBound : fraction word < 2^52 := Nat.mod_lt _ (by decide)
  have small : fraction word / 2^51 < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^51)).2 fracBound
  rw [show fpFormat64.fracBits - 1 = 51 by decide, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod, Nat.mod_eq_of_lt small]
  have nonzero : (fraction word != 0) = true := by simp [live]
  rw [nonzero]
  change ((fraction word / 2^51) == 0) = decide (fraction word < 2^51)
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, Nat.div_eq_zero_iff, show (2^51 : Nat) ≠ 0 by decide, false_or]

private theorem infinity_unpack (word : Word) (exp : exponent word = 2047) (zero : fraction word = 0) :
    fpFormat64.unpackFp word = .inf (sign word) := by
  unfold FpFormat.unpackFp
  dsimp only
  erw [unpackRaw_eq word, exp, zero]
  rfl

def addFlags (flags : Exceptions) : BitVec 32 :=
  (if flags.invalid then fpsrIOC else 0#32) ||| roundFlags flags

private theorem roundFlags_only (s : Bool) (n : Nat) :
    addFlags (roundUnits s n).2 = roundFlags (roundUnits s n).2 := by
  unfold addFlags
  have valid : (roundUnits s n).2.invalid = false := by
    unfold roundUnits
    split
    · rfl
    · dsimp only
      split <;> split <;> rfl
  simp [valid]

private theorem finite_sum (a b : Word) (aFinite : exponent a ≠ 2047) (bFinite : exponent b ≠ 2047)
    (aLive : coefficient a ≠ 0) (bLive : coefficient b ≠ 0) :
    let m := addFiniteDyadic fpFormat64 .RNE (sign a) (coefficient a) ((scale a : Int)-1074)
      (sign b) (coefficient b) ((scale b : Int)-1074)
    let total := signedUnits a + signedUnits b
    let r := roundUnits (total < 0) total.natAbs
    BitVec.ofNat 64 m.1 = r.1 ∧ m.2 = roundFlags r.2 := by
  have units_eq (w : Word) : signedUnits w = signedCoeff (sign w) (coefficient w*2^(scale w)) := rfl
  simp only [units_eq]
  by_cases order : scale b ≤ scale a
  · by_cases near : scale a - scale b ≤ 110
    · exact addDyadic_close_ordered _ _ _ _ _ _
        (Nat.pos_of_ne_zero aLive) (Nat.pos_of_ne_zero bLive) order near
    · have normal : exponent a ≠ 0 := by
        intro bad
        simp [scale, bad] at near
      exact addDyadic_far_ordered _ _ _ _ _ _ (coefficient_normal a normal) (coefficient_lt a)
        (Nat.pos_of_ne_zero bLive) (coefficient_lt b) (by omega) (finite_scale a aFinite)
  · have swap : addFiniteDyadic fpFormat64 .RNE (sign a) (coefficient a) ((scale a : Int)-1074)
        (sign b) (coefficient b) ((scale b : Int)-1074) =
      addFiniteDyadic fpFormat64 .RNE (sign b) (coefficient b) ((scale b : Int)-1074)
        (sign a) (coefficient a) ((scale a : Int)-1074) := by
      have small : ¬ (scale a : Int) - 1074 ≥ (scale b : Int) - 1074 := by omega
      have big : (scale b : Int) - 1074 ≥ (scale a : Int) - 1074 := by omega
      unfold addFiniteDyadic
      simp only [if_neg small, if_pos big]
    simp only [swap]
    rw [Int.add_comm]
    by_cases near : scale b - scale a ≤ 110
    · exact addDyadic_close_ordered _ _ _ _ _ _
        (Nat.pos_of_ne_zero bLive) (Nat.pos_of_ne_zero aLive) (by omega) near
    · have normal : exponent b ≠ 0 := by
        intro bad
        simp [scale, bad] at near
      exact addDyadic_far_ordered _ _ _ _ _ _ (coefficient_normal b normal) (coefficient_lt b)
        (Nat.pos_of_ne_zero aLive) (coefficient_lt a) (by omega) (finite_scale b bFinite)

theorem fpAdd_count (a b : Word) (bSign : sign b = false) (bFinite : exponent b < 2047) :
    let actual := fpAdd fpFormat64 .RNE a b
    let expected := addCount .arm64 a b
    actual.1 = expected.1 ∧ actual.2 = addFlags expected.2 := by
  have bFinite' : exponent b ≠ 2047 := by omega
  have bNoNaN : isNaN b = false := by simp [isNaN, bFinite']
  have possible (w : Word) (finite : exponent w ≠ 2047) :
      fpFormat64.unpackFp w = .zero (sign w) ∨
      fpFormat64.unpackFp w = .finite (sign w) (coefficient w) ((scale w : Int)-1074) := by
    by_cases zero : coefficient w = 0
    · exact Or.inl (zero_unpack w zero)
    · exact Or.inr (finite_unpack w finite zero)
  by_cases exceptional : exponent a = 2047
  · by_cases empty : fraction a = 0
    · have aInf : isInfinity a = true := by simp [isInfinity, exceptional, empty]
      have aNotNan : isNaN a = false := by simp [isNaN, exceptional, empty]
      unfold fpAdd processNaNs2 addCount
      rw [infinity_unpack a exceptional empty, aInf, aNotNan]
      rcases possible b bFinite' with h | h <;> rw [h] <;>
        simp [addFlags, roundFlags]
    · have nan : isNaN a = true := by simp [isNaN, exceptional, empty]
      have qnan : isSignaling a = false → a ||| 0x0008000000000000 = a := by
        intro q
        have high : 2^51 ≤ fraction a := by
          simp [isSignaling, nan] at q
          omega
        have one : a.getLsbD 51 = true := by
          rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
          have exact : (a.toNat / 2^51) % 2 = 1 := by
            have fracBound := Nat.mod_lt a.toNat (by decide : 0 < 2^52)
            have eq : a.toNat % 2^52 / 2^51 = a.toNat / 2^51 % 2 := by
              exact Nat.mod_mul_right_div_self _ _ _
            rw [← eq]
            change fraction a / 2^51 = 1
            have bound : fraction a < 2^52 := Nat.mod_lt _ (by decide)
            apply Nat.le_antisymm
            · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^51)).2 bound)
            · exact (Nat.le_div_iff_mul_le (by decide : 0 < 2^51)).2 high
          simp [exact]
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_or]
        by_cases ix : i = 51
        · subst i
          simp [one]
        · have clear : (0x0008000000000000#64).getLsbD i = false := by
            change (2^51 : Nat).testBit i = false
            rw [Nat.testBit_two_pow]
            simp [Ne.symm ix]
          simp [clear]
      unfold fpAdd processNaNs2 addCount
      rw [nan_unpack a exceptional empty, nan]
      rcases possible b bFinite' with h | h <;> rw [h] <;>
        cases signal : isSignaling a
      all_goals
        constructor
        · first | exact (qnan signal).symm | rfl
        · simp [addFlags, roundFlags]
  · have aNotNaN : isNaN a = false := by simp [isNaN, exceptional]
    have aNotInf : isInfinity a = false := by simp [isInfinity, exceptional]
    have bWord : signedUnits b = Int.ofNat (units b) := by simp [signedUnits, bSign]
    -- Handle exact zero additions before the nonzero alignment paths.
    by_cases aZero : coefficient a = 0
    · by_cases bZero : coefficient b = 0
      · have both : signedUnits a + Int.ofNat (units b) = 0 := by
          simp [signedUnits, units_coefficient, aZero, bZero]
        unfold fpAdd processNaNs2 addCount
        rw [zero_unpack a aZero, zero_unpack b bZero, bSign, aNotNaN, aNotInf, both]
        cases sign a <;> simp [addFlags, roundFlags, roundUnits, encode] <;> rfl
      · have aUnit : signedUnits a = 0 := by simp [signedUnits, units_coefficient, aZero]
        have exactAddition := roundUnits_original b bFinite
        rw [bSign] at exactAddition
        unfold fpAdd processNaNs2 addCount
        rw [zero_unpack a aZero, finite_unpack b bFinite' bZero, aNotNaN, aNotInf]
        have nonneg : ¬ (((units b : Nat) : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
        simp [aUnit, nonneg, exactAddition, addFlags, roundFlags]
    · by_cases bZero : coefficient b = 0
      · have aUnit : units a ≠ 0 := by rw [units_coefficient]; exact Nat.mul_ne_zero aZero (Nat.ne_of_gt (Nat.two_pow_pos _))
        have bUnit : units b = 0 := by simp [units_coefficient, bZero]
        have signEq : decide (signedUnits a < 0) = sign a := coefficient_sign aUnit
        have absEq : (signedUnits a).natAbs = units a := coefficient_abs _ _
        have exactAddition := roundUnits_original a (by
          have h : exponent a < 2048 := Nat.mod_lt _ (by decide)
          omega)
        unfold fpAdd processNaNs2 addCount
        rw [finite_unpack a exceptional aZero, zero_unpack b bZero, aNotNaN, aNotInf]
        simp [bUnit, signEq, absEq, exactAddition, addFlags, roundFlags]
      · have sum := finite_sum a b exceptional bFinite' aZero bZero
        rw [bWord] at sum
        unfold fpAdd processNaNs2 addCount
        rw [finite_unpack a exceptional aZero, finite_unpack b bFinite' bZero, aNotNaN, aNotInf]
        simp only [Bool.false_eq_true, if_false]
        rw [roundFlags_only]
        generalize addFiniteDyadic fpFormat64 .RNE (sign a) (coefficient a) ((scale a : Int)-1074)
          (sign b) (coefficient b) ((scale b : Int)-1074) = actual at sum ⊢
        cases actual
        exact sum

#print axioms Libp2p.BehaviourPenalty.ARM64.fpAdd_count
end Libp2p.BehaviourPenalty.ARM64
