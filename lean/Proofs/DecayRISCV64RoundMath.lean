import Proofs.DecayRISCV64Pack
import Proofs.DecayRISCV64Threshold

namespace Libp2p.Decay.RISCV64

private theorem int_cast (n : Nat) : Int.ofNat n = (n : Int) := rfl

theorem inputPower_bounds (a b : Word) (fa : exponent a ≠ 2047) (fb : exponent b ≠ 2047) :
    -2148 ≤ power a + power b ∧ power a + power b ≤ 1942 := by
  have ba : exponent a < 2048 := Nat.mod_lt _ (by decide)
  have bb : exponent b < 2048 := Nat.mod_lt _ (by decide)
  unfold power
  simp only [int_cast]
  omega

theorem round_window (c d : Nat) :
    let rounded := (round c ((d : Int))).1
    c / 2^d ≤ rounded ∧ rounded ≤ c / 2^d + 1 := by
  cases d with
  | zero => simp [round]
  | succ n =>
    have positive : 0 < n+1 := by omega
    dsimp only
    rw [← round_guard_sticky c (n+1) positive]
    dsimp only
    split <;> omega

theorem quantum_bounds (c d : Nat) (p : Int) (nonzero : c ≠ 0)
    (cap : c < 2^106) (plo : -2148 ≤ p) (phi : p ≤ 1944)
    (distance : max (-1074) (p + (c.log2 : Int) - 52) - p = (d : Int)) :
    let q := max (-1074) (p + (c.log2 : Int) - 52)
    let rounded := (round c ((d : Int))).1
    d ≤ 2148 ∧ 1 ≤ q + 1075 ∧ q + 1075 ≤ 4096 ∧
      c / 2^d < 2^53 ∧ rounded ≤ 2^53 ∧
      (rounded < 2^52 → q = -1074) ∧
      (d ≥ 128 → q = -1074) := by
  let q := max (-1074) (p + (c.log2 : Int) - 52)
  have distance' : q - p = (d : Int) := distance
  have lBounds : 2^c.log2 ≤ c ∧ c < 2^(c.log2 + 1) := (Nat.log2_eq_iff nonzero).mp rfl
  have logSmall : c.log2 < 106 := (Nat.log2_lt nonzero).mpr cap
  have qLow : (-1074 : Int) ≤ q := Int.le_max_left ..
  have ideal : p + (c.log2 : Int) - 52 ≤ q := Int.le_max_right ..
  have one : c.log2 + 1 ≤ d + 53 := by omega
  have powLe : (2 : Nat)^(c.log2 + 1) ≤ 2^(d+53) := Nat.pow_le_pow_right (by decide) one
  have quotient : c / 2^d < 2^53 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
    rw [← Nat.pow_add, Nat.add_comm]
    exact Nat.lt_of_lt_of_le lBounds.2 powLe
  have bounds := round_window c d
  have qHigh : q ≤ max (-1074) (p + 105 - 52) := by
    unfold q
    omega
  refine ⟨?_, ?_, ?_, quotient, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · dsimp only at bounds
    omega
  · intro small
    by_cases q0 : q = -1074
    · exact q0
    · have qIdeal : q = p + (c.log2 : Int) - 52 := by unfold q at *; omega
      have logEq : c.log2 = d + 52 := by omega
      have lower : 2^52 ≤ c / 2^d := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos d), ← Nat.pow_add, Nat.add_comm, ← logEq]
        exact lBounds.1
      dsimp only at bounds
      omega
  · intro many
    unfold q at *
    omega

private theorem remainder_far (c d : Nat) (large : 128 ≤ d) (cap : c < 2^106) :
    c < 2^(d-1) := by
  have h : 106 ≤ d - 1 := by omega
  exact Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide) h)

theorem round_far (c d : Nat) (large : 128 ≤ d) (cap : c < 2^106) (positive : c ≠ 0) :
    round c ((d : Int)) = (0, true) := by
  have side : c < 2^(d-1) := remainder_far c d large cap
  have lo : c < 2^d := Nat.lt_of_lt_of_le side
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1))
  rw [← round_guard_sticky c d (by omega)]
  simp only [Nat.div_eq_of_lt lo, Nat.mod_eq_of_lt lo, Nat.mod_eq_of_lt side,
    decide_eq_false (Nat.not_le.mpr side), Bool.false_and, Bool.false_or, Bool.false_eq_true, if_false,
    Nat.add_zero, bne_iff_ne.mpr positive]

theorem round_zero_distance (c : Nat) : round c (0 : Int) = (c, false) := by
  simp [round]

private theorem fraction_after_carry (rounded : Nat) (small : 2^52 ≤ rounded) (big : rounded ≤ 2^53) :
    rounded / 2^carryAmount rounded % 2^52 =
      (if 2^53 ≤ rounded then rounded / 2 else rounded) - 2^52 := by
  by_cases carry : 2^53 ≤ rounded
  · have exactTop : rounded = 2^53 := by omega
    rw [carryAmount, if_pos carry, if_pos carry, exactTop]
  · rw [carryAmount, if_neg carry, if_neg carry]
    simp only [Nat.pow_zero, Nat.div_one]
    omega

theorem packed_reference_value (n : Bool) (c d : Nat) (p : Int) (nz : c ≠ 0)
    (roundedBound : (round c ((d : Int))).1 ≤ 2^53)
    (distance : max (-1074) (p + (c.log2 : Int) - 52) - p = (d : Int))
    (subnormal : (round c ((d : Int))).1 < 2^52 →
      max (-1074) (p + (c.log2 : Int) - 52) = -1074) :
    let q := max (-1074) (p + (c.log2 : Int) - 52)
    packedValue n (q+1075).toNat (round c ((d : Int))).1 = (roundProduct n c p).1 := by
  let q := max (-1074) (p + (c.log2 : Int) - 52)
  let rounded := (round c ((d : Int))).1
  have distance' : q - p = (d : Int) := distance
  have lo : -1074 ≤ q := Int.le_max_left ..
  change packedValue n (q+1075).toNat (round c (d : Int)).1 = _
  unfold roundProduct
  rw [if_neg nz]
  dsimp only
  rw [show max (-1074) (p + Int.ofNat c.log2 - 52) = q from rfl]
  rw [distance']
  generalize rh : (round c (d : Int)).1 = rounded at roundedBound subnormal ⊢
  by_cases small : rounded < 2^52
  · have unit : q = -1074 := subnormal small
    simp only [packedValue, if_pos small, if_pos (And.intro unit small)]
  · rw [if_neg (fun h : q = -1074 ∧ rounded < 2^52 => small h.2), packedValue, if_neg small]
    have actualCarry : q + (if 2^53 ≤ rounded then 1076 else 1075) =
        (q+1075) + Int.ofNat (carryAmount rounded) := by
      unfold carryAmount
      simp only [int_cast]
      split <;> omega
    have sameExp : (q + (if 2^53 ≤ rounded then 1076 else 1075)).toNat =
        (q+1075).toNat + carryAmount rounded := by
      rw [actualCarry]
      simp only [int_cast]
      omega
    have over : 2047 ≤ q + (if 2^53 ≤ rounded then 1076 else 1075) ↔
        2047 ≤ (q+1075).toNat + carryAmount rounded := by
      rw [← sameExp]
      omega
    by_cases overflow : 2047 ≤ (q+1075).toNat + carryAmount rounded
    · rw [if_pos overflow, if_pos (over.mpr overflow)]
    · rw [if_neg overflow, if_neg (fun h => overflow (over.mp h)), sameExp,
        fraction_after_carry rounded (by omega) roundedBound]

def normalTiny (c : Nat) (p : Int) : Bool :=
  decide (p + (c.log2 : Int) = -1023 ∧ (round c (p + (c.log2 : Int) - 52 - p)).1 < 2^53)

def priorFlags (rounded : Nat) (inexact tiny : Bool) : Word :=
  if 2^52 ≤ rounded ∧ (inexact && tiny) = true then bitWord inexact ||| 2 else bitWord inexact

theorem tiny_top {c : Nat} {p : Int} (h : normalTiny c p = true) :
    p + (c.log2 : Int) = -1023 := (of_decide_eq_true h).1

theorem packed_reference_flags (n : Bool) (c d : Nat) (p : Int) (nz : c ≠ 0)
    (distance : max (-1074) (p + (c.log2 : Int) - 52) - p = (d : Int))
    (subnormal : (round c (d : Int)).1 < 2^52 → max (-1074) (p + (c.log2 : Int) - 52) = -1074) :
    let q := max (-1074) (p + (c.log2 : Int) - 52)
    let rounded := (round c (d : Int)).1
    let inexact := (round c (d : Int)).2
    (packedFlags (q+1075).toNat rounded (priorFlags rounded inexact (normalTiny c p))).setWidth 5 =
      raisedFlags (roundProduct n c p).2 := by
  let q := max (-1074) (p + (c.log2 : Int) - 52)
  have distance' : q - p = (d : Int) := distance
  have lo : -1074 ≤ q := Int.le_max_left ..
  change (packedFlags (q+1075).toNat (round c (d : Int)).1 (priorFlags (round c (d : Int)).1
      (round c (d : Int)).2 (normalTiny c p))).setWidth 5 = _
  unfold roundProduct
  rw [if_neg nz]
  dsimp only
  rw [show max (-1074) (p + Int.ofNat c.log2 - 52) = q from rfl, distance']
  simp only [int_cast]
  generalize hr : (round c (d : Int)).1 = rounded at subnormal ⊢
  generalize hi : (round c (d : Int)).2 = inexact
  generalize hTiny : normalTiny c p = tiny
  have h' : decide (p + (c.log2 : Int) = -1023 ∧
      (round c (p + (c.log2 : Int) - 52 - p)).1 < 2^53) = tiny := hTiny
  rw [h']
  by_cases small : rounded < 2^52
  · have unit : q = -1074 := subnormal small
    have noUp : ¬ 2^52 ≤ rounded := by omega
    simp only [packedFlags, if_pos small, if_pos (And.intro unit small), priorFlags, noUp, false_and, if_false]
    cases inexact <;> rfl
  · rw [if_neg (fun h : q = -1074 ∧ rounded < 2^52 => small h.2), packedFlags, if_neg small]
    have normal : 2^52 ≤ rounded := by omega
    have actualCarry : q + (if 2^53 ≤ rounded then 1076 else 1075) =
        (q+1075) + Int.ofNat (carryAmount rounded) := by
      unfold carryAmount
      simp only [int_cast]
      split <;> omega
    have sameExp : (q + (if 2^53 ≤ rounded then 1076 else 1075)).toNat =
        (q+1075).toNat + carryAmount rounded := by
      rw [actualCarry]
      simp only [int_cast]
      omega
    have over : 2047 ≤ q + (if 2^53 ≤ rounded then 1076 else 1075) ↔
        2047 ≤ (q+1075).toNat + carryAmount rounded := by
      rw [← sameExp]
      omega
    by_cases overflow : 2047 ≤ (q+1075).toNat + carryAmount rounded
    · rw [if_pos overflow, if_pos (over.mpr overflow)]
      change (5#64).setWidth 5 = raisedFlags { overflow := true, inexact := true }
      decide +kernel
    · rw [if_neg overflow, if_neg (fun h => overflow (over.mp h))]
      cases inexact <;> cases tiny <;> simp only [raisedFlags, priorFlags, normal, true_and, Bool.false_and,
        Bool.true_and, Bool.false_eq_true, if_false, if_true] <;> rfl

theorem carry_underflow_reference (hi lo : Word) (d : Nat) (p : Int)
    (positive : 0 < d) (bound : d < 128)
    (fits : (hi ++ lo).toNat / 2^d + 1 < 2^64)
    (distance : max (-1074) (p + ((hi ++ lo).toNat.log2 : Int) - 52) - p = (d : Int)) :
    let c := (hi ++ lo).toNat
    let q := max (-1074) (p + (c.log2 : Int) - 52)
    let rounded := (round c (d : Int)).1
    let inexact := (round c (d : Int)).2
    let x := exactShift hi lo d
    let up := x.guard && (x.sticky || x.kept.toNat % 2 == 1)
    (decide (q = -1074) && up && !x.next && decide (rounded = 2^52)) =
      (decide (2^52 ≤ rounded) && (inexact && normalTiny c p)) := by
  let c := (hi ++ lo).toNat
  let q := max (-1074) (p + (c.log2 : Int) - 52)
  let rounded := (round c (d : Int)).1
  let inexact := (round c (d : Int)).2
  let x := exactShift hi lo d
  let up := x.guard && (x.sticky || x.kept.toNat % 2 == 1)
  let kept := c / 2^d
  have rawParts : c = hi.toNat * 2^64 + lo.toNat := by
    change (hi ++ lo).toNat = _
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
  have keepValue : x.kept.toNat = kept := by
    change (exactShift hi lo d).kept.toNat = _
    rw [kept_value, ← rawParts]
    exact Nat.mod_eq_of_lt (by
      have fits' : kept + 1 < 2^64 := fits
      omega)
  have upValue : rounded = kept + if up then 1 else 0 := by
    have basic := congrArg Prod.fst (round_shifted_reference hi lo d positive (by omega) fits)
    change (x.kept + bitWord up).toNat = rounded at basic
    have bitNat (which : Bool) : (bitWord which).toNat = if which then 1 else 0 := by
      cases which <;> rfl
    rw [BitVec.toNat_add, keepValue, bitNat] at basic
    have tight : kept + (if up then 1 else 0) < 2^64 := by
      have fits' : kept + 1 < 2^64 := fits
      split <;> omega
    rw [Nat.mod_eq_of_lt tight] at basic
    exact basic.symm
  have lost : inexact = (x.guard || x.sticky) :=
    (congrArg Prod.snd (round_shifted_reference hi lo d positive (by omega) fits)).symm
  have distance' : q - p = (d : Int) := distance
  have retainedNear (held : kept = 2^52 - 1) : c.log2 = d + 51 := by
    have p2 : 0 < 2^d := Nat.two_pow_pos _
    have floor : 2^51 ≤ kept := by rw [held]; decide
    have ceiling : kept < 2^52 := by rw [held]; decide
    have lower : 2^(d+51) ≤ c := by
      rw [Nat.pow_add, Nat.mul_comm]
      exact (Nat.le_div_iff_mul_le p2).mp floor
    have upper : c < 2^(d+51+1) := by
      rw [show d+51+1 = 52+d by omega, Nat.pow_add]
      exact (Nat.div_lt_iff_lt_mul p2).mp ceiling
    exact (Nat.log2_eq_iff (by
      intro zero
      rw [zero] at lower
      exact (Nat.not_le_of_gt (Nat.two_pow_pos _)) lower)).mpr ⟨lower, upper⟩
  have tinyTest (unit : q = -1074) (top : p + (c.log2 : Int) = -1023)
      (retained : kept = 2^52-1) (guard : x.guard = true) :
      normalTiny c p = true ↔ x.next = false := by
    have unbounded : p + (c.log2 : Int) - 52 - p = (↑(d-1) : Int) := by omega
    unfold normalTiny
    rw [decide_eq_true_eq, unbounded]
    simp only [top, true_and]
    exact rounding_next_is_tiny hi lo d positive (by omega) retained guard
  have exactImpliesGuard (h : up = true) : x.guard = true :=
    (by simpa only [up, Bool.and_eq_true] using h : x.guard = true ∧ _).1
  change (decide (q = -1074) && up && !x.next && decide (rounded = 2^52)) =
      (decide (2^52 ≤ rounded) && (inexact && normalTiny c p))
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨unit, inc⟩, next⟩, result⟩
    have keptMax : kept = 2^52 - 1 := by rw [inc, if_pos rfl, result] at upValue; omega
    have top : p + (c.log2 : Int) = -1023 := by rw [retainedNear keptMax]; omega
    have guard := exactImpliesGuard inc
    have isLost : inexact = true := by rw [lost, guard, Bool.true_or]
    exact ⟨by omega, isLost, (tinyTest unit top keptMax guard).mpr next⟩
  · rintro ⟨whole, _, tiny⟩
    have top := tiny_top tiny
    have unit : q = -1074 := by
      unfold q
      rw [top]
      decide
    have logEq : c.log2 + 1 = d + 52 := by omega
    have topBound : c < 2^(d+52) := by
      have cNZ : c ≠ 0 := by
        intro zero
        have empty : kept = 0 := by unfold kept; rw [zero, Nat.zero_div]
        rw [empty] at upValue
        split at upValue <;> omega
      rw [← logEq]
      exact ((Nat.log2_eq_iff cNZ).mp rfl).2
    have trunc : kept < 2^52 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← Nat.pow_add, Nat.add_comm]
      exact topBound
    have inc : up = true := by
      cases h : up
      · rw [h, if_neg (by decide)] at upValue
        omega
      · rfl
    rw [inc, if_pos rfl] at upValue
    have keptMax : kept = 2^52 - 1 := by omega
    have next := (tinyTest unit top keptMax (exactImpliesGuard inc)).mp tiny
    exact ⟨⟨⟨unit, inc⟩, next⟩, by omega⟩

private theorem encoded_magnitude (sign : Bool) (e f : Nat) (exp : e < 2048) (frac : f < 2^52) :
    magnitude (encode sign e f) = e * 2^52 + f := by
  have magnitudeBound : e * 2^52 + f < 2^63 := by omega
  have rawBound : (if sign then 2^63 else 0) + e * 2^52 + f < 2^64 := by cases sign <;> simp <;> omega
  unfold magnitude encode
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt rawBound]
  cases sign
  · simpa only [Bool.false_eq_true, if_false, Nat.zero_add] using Nat.mod_eq_of_lt magnitudeBound
  · have eq : (2 : Nat)^63 + e * 2^52 + f = 2^63 + (e * 2^52 + f) := by rw [Nat.add_assoc]
    simp only [if_true, eq, Nat.add_mod_left, Nat.mod_eq_of_lt magnitudeBound]

theorem packed_non_nan (negative : Bool) (biased rounded : Nat) :
    isNaN (packedValue negative biased rounded) = false := by
  unfold packedValue
  rw [nan_magnitude]
  by_cases sub : rounded < 2^52
  · rw [if_pos sub, encoded_magnitude _ _ _ (by decide) sub]
    exact decide_eq_false (by omega)
  · rw [if_neg sub]
    by_cases overflow : 2047 ≤ biased + carryAmount rounded
    · rw [if_pos overflow, encoded_magnitude _ _ _ (by decide) (by decide)]
      decide
    · rw [if_neg overflow, encoded_magnitude _ _ _ (by omega) (Nat.mod_lt _ (by decide))]
      have bound : rounded / 2^carryAmount rounded % 2^52 < 2^52 := Nat.mod_lt _ (by decide)
      exact decide_eq_false (by omega)

end Libp2p.Decay.RISCV64
