import Proofs.BehaviourPenaltyARM64AddAlignment
import Proofs.BehaviourPenaltyARM64Sticky

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

theorem neighborhood (negative subtract : Bool) (a k tail : Nat)
    (aMin : 2^52 ≤ a) (aMax : a < 2^53) (live : 0 < tail)
    (small : 4 * tail < 2^k) (finite : k < 2046) :
    roundUnits negative (if subtract then a * 2^k - tail else a * 2^k + tail) =
      (encode negative (k + 1) (a - 2^52), {inexact := true}) := by
  cases subtract
  · simp only [Bool.false_eq_true, if_false]
    rw [normal_adjacent_upper negative a k tail aMin aMax finite (by omega)]
    simp [Nat.ne_of_gt live]
  · exact normal_adjacent_lower negative a k tail aMin aMax finite live small

private theorem scaled_adjustment (a δ d s : Nat) (subtract : Bool) :
    (if subtract then a * 2^d - δ else a * 2^d + δ) * 2^s =
      if subtract then a * 2^(d+s) - δ * 2^s else a * 2^(d+s) + δ * 2^s := by
  cases subtract
  · simp [Nat.pow_add, Nat.add_mul, Nat.mul_assoc]
  · simp [Nat.pow_add, Nat.sub_mul, Nat.mul_assoc]

private theorem small_scaled {δ d s : Nat} (small : 4 * δ < 2^d) :
    4 * (δ * 2^s) < 2^(d+s) := by
  rw [← Nat.mul_assoc, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)

private theorem rounded_neighborhood (negative subtract : Bool) (a d δ scale : Nat)
    (aMin : 2^52 ≤ a) (aMax : a < 2^53) (positive : 0 < δ)
    (small : 4 * δ < 2^d) (finite : d+scale < 2046) :
    let m := if subtract then a*2^d - δ else a*2^d + δ
    let actual := roundDyadic fpFormat64 .RNE negative m ((scale : Int) - 1074) false
    BitVec.ofNat 64 actual.1 = encode negative (d+scale+1) (a-2^52) ∧ actual.2 = fpsrIXC := by
  let m := if subtract then a*2^d - δ else a*2^d + δ
  have exact := roundDyadic_exactUnits negative m scale
  have near := neighborhood negative subtract a (d+scale) (δ * 2^scale) aMin aMax
    (Nat.mul_pos positive (Nat.two_pow_pos _)) (small_scaled small) finite
  change BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE negative m ((scale : Int)-1074) false).1 =
    (roundUnits negative (m * 2^scale)).1 ∧
    (roundDyadic fpFormat64 .RNE negative m ((scale : Int)-1074) false).2 =
      roundFlags (roundUnits negative (m * 2^scale)).2 at exact
  rw [scaled_adjustment, near] at exact
  simpa [roundFlags] using exact

private theorem rounded_neighborhood_sticky (negative subtract : Bool) (a δ s : Nat)
    (aMin : 2^52 ≤ a) (aMax : a < 2^53) (delta : δ < 2^53)
    (positive : 0 < s) (finite : 110+s < 2046) :
    let m := if subtract then a*2^110 - δ - 1 else a*2^110 + δ
    let actual := roundDyadic fpFormat64 .RNE negative m ((s : Int) - 1074) true
    BitVec.ofNat 64 actual.1 = encode negative (110+s+1) (a-2^52) ∧ actual.2 = fpsrIXC := by
  let m := if subtract then a*2^110 - δ - 1 else a*2^110 + δ
  have large : 52 < m.log2 := by
    have low : 2^53 ≤ m := by dsimp [m]; split <;> omega
    exact (Nat.le_log2 (by omega : m ≠ 0)).2 low
  let total := roundDyadic fpFormat64 .RNE negative m ((s : Int)-1074) true
  change BitVec.ofNat 64 total.1 = _ ∧ total.2 = _
  have binary : 2*m+1 = if subtract then a*2^111 - (2*δ+1) else a*2^111 + (2*δ+1) := by
    dsimp [m]
    cases subtract <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega
  have expanded := expand_sticky negative m ((s : Int)-1074) large (by omega)
  have sEq : (s : Int)-1074-1 = ((s-1 : Nat) : Int)-1074 := by omega
  rw [binary, sEq] at expanded
  unfold total
  rw [expanded]
  have result := rounded_neighborhood negative subtract a 111 (2*δ+1) (s-1) aMin aMax
    (by omega) (by omega) (by omega)
  have exponent : 111 + (s-1) + 1 = 110+s+1 := by omega
  rw [← exponent]
  exact result

private theorem split_tail (b shift : Nat) (nz : 0 < b) (bounded : b < 2^53) :
    let q := if shift > 256 then 0 else b >>> shift
    let sticky := if shift > 256 then (b != 0) else (b &&& ((1 <<< shift) - 1)) != 0
    q < 2^53 ∧ (sticky = false → 0 < q) := by
  by_cases huge : shift > 256
  · simp [huge, Nat.ne_of_gt nz]
  · simp only [if_neg huge, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.and_two_pow_sub_one_eq_mod, bne_eq_false_iff_eq]
    refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) bounded, ?_⟩
    intro exactWord
    have all := Nat.mod_add_div b (2^shift)
    rw [exactWord, Nat.zero_add] at all
    apply Nat.pos_of_ne_zero
    intro gone
    rw [gone, Nat.mul_zero] at all
    omega

theorem addDyadic_far_ordered (a b : Nat) (s t : Bool) (k l : Nat)
    (aMin : 2^52 ≤ a) (aMax : a < 2^53) (bn : 0 < b) (bMax : b < 2^53)
    (far : 110 < k-l) (finite : k < 2046) :
    let actual := addFiniteDyadic fpFormat64 .RNE s a ((k : Int) - 1074) t b ((l : Int) - 1074)
    let total := signedCoeff s (a*2^k) + signedCoeff t (b*2^l)
    let expected := roundUnits (total < 0) total.natAbs
    BitVec.ofNat 64 actual.1 = expected.1 ∧ actual.2 = roundFlags expected.2 := by
  let upper := (k : Int)-1074
  let lower := (l : Int)-1074
  let scale := k-110
  let d := k-l-110
  let q := if d > 256 then 0 else b >>> d
  let sticky := if d > 256 then b != 0 else (b &&& ((1 <<< d) - 1)) != 0
  let subtract := s != t
  let main := a * 2^110
  have order : l ≤ k := by omega
  have order' : lower ≤ upper := by dsimp [lower, upper]; omega
  have diff : (upper - lower).toNat = k-l := by dsimp [lower, upper]; omega
  have scalePositive : 0 < scale := by dsimp [scale]; omega
  have scaled : 110 + scale = k := by dsimp [scale]; omega
  have scalePower : upper - Int.ofNat 110 = (scale : Int) - 1074 := by
    change (k : Int) - 1074 - 110 = (scale : Int) - 1074
    dsimp [scale]
    omega
  obtain ⟨low, exactTail⟩ := split_tail b d bn bMax
  have room : q < main := by
    change q < a * 2^110
    omega
  have selected :
      addFiniteDyadic fpFormat64 .RNE s a upper t b lower =
        if sticky then
          roundDyadic fpFormat64 .RNE s (if subtract then main-q-1 else main+q)
            ((scale : Int)-1074) true
        else
          roundDyadic fpFormat64 .RNE s (if subtract then main-q else main+q)
            ((scale : Int)-1074) false := by
    unfold addFiniteDyadic
    have size : 2 * fpFormat64.fracBits + 6 = 110 := rfl
    simp only [if_pos order', diff, size, if_neg (Nat.not_le.mpr far)]
    rw [scalePower]
    change (if s == t then roundDyadic fpFormat64 .RNE s (a <<< 110 + q) ((scale : Int)-1074) sticky
      else if !sticky then
        if a <<< 110 == q then (fpFormat64.packZero _, 0#32)
        else if a <<< 110 > q then roundDyadic fpFormat64 .RNE s (a <<< 110-q) ((scale : Int)-1074) false
        else roundDyadic fpFormat64 .RNE t (q-a <<< 110) ((scale : Int)-1074) false
      else roundDyadic fpFormat64 .RNE s (a <<< 110-q-1) ((scale : Int)-1074) true) = _
    rw [Nat.shiftLeft_eq, show a * 2^110 = main from rfl]
    cases eq : s == t <;> cases flag : sticky <;>
      simp only [eq, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        subtract, bne, if_pos room, beq_eq_false_iff_ne.mpr (Nat.ne_of_gt room)]
  have computed :
      BitVec.ofNat 64 (addFiniteDyadic fpFormat64 .RNE s a upper t b lower).1 =
        encode s (k+1) (a-2^52) ∧
      (addFiniteDyadic fpFormat64 .RNE s a upper t b lower).2 = fpsrIXC := by
    rw [selected, ← scaled]
    cases flag : sticky
    · simp only [Bool.false_eq_true, if_false]
      exact rounded_neighborhood s subtract a 110 q scale aMin aMax (exactTail flag)
        (by omega) (scaled ▸ finite)
    · simp only [if_true]
      exact rounded_neighborhood_sticky s subtract a q scale aMin aMax low scalePositive (scaled ▸ finite)
  have gap : 4*b < 2^(k-l) := by
    have high : 4*b < 2^110 := by omega
    exact Nat.lt_of_lt_of_le high (Nat.pow_le_pow_right (by decide) (by omega))
  have actualSmall : 4 * (b*2^l) < 2^k := by
    rw [← Nat.sub_add_cancel order]
    exact small_scaled gap
  have positive : 0 < b*2^l := Nat.mul_pos bn (Nat.two_pow_pos _)
  let magnitude := if subtract then a*2^k-b*2^l else a*2^k+b*2^l
  have large : b*2^l < a*2^k := by
    have grow : 2^k ≤ a*2^k := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2^k) (show 1 ≤ a by omega)
    omega
  have raw :
      signedCoeff s (a*2^k) + signedCoeff t (b*2^l) = signedCoeff s magnitude := by
    by_cases eq : s = t
    · subst t
      simp [magnitude, subtract, signedCoeff_add]
    · have opp : t = !s := by cases t <;> cases s <;> first | rfl | exact False.elim (eq rfl)
      have notEq : (s == t) = false := beq_eq_false_iff_ne.mpr eq
      have select : magnitude = a*2^k-b*2^l := by
        simp [magnitude, subtract, bne, notEq]
      rw [select, opp, signedCoeff_sub _ _ _ (Nat.le_of_lt large)]
  have magPos : 0 < magnitude := by dsimp [magnitude]; split <;> omega
  have ideal := neighborhood s subtract a k (b*2^l) aMin aMax positive actualSmall finite
  change BitVec.ofNat 64 (addFiniteDyadic fpFormat64 .RNE s a upper t b lower).1 = _ ∧ _
  rw [raw, coefficient_sign (Nat.ne_of_gt magPos), coefficient_abs]
  change _ = (roundUnits s magnitude).1 ∧ _ = roundFlags (roundUnits s magnitude).2
  rw [ideal]
  simpa [roundFlags] using computed

end Libp2p.BehaviourPenalty.ARM64
