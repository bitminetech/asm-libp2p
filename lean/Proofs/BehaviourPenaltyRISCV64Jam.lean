import Proofs.BehaviourPenaltyRounding

namespace Libp2p.BehaviourPenalty.RISCV64

theorem nearest_open_bucket (center shift xScale yScale xTail yTail : Nat) (positive : 0 < shift)
    (xPos : 0 < xTail) (yPos : 0 < yTail) (xBound : xTail < 2^xScale)
    (yBound : yTail < 2^yScale) :
    nearest (center * 2^xScale + xTail) (shift + xScale) =
      nearest (center * 2^yScale + yTail) (shift + yScale) := by
  rw [nearest_sticky_tail center xTail shift xScale positive xBound,
    nearest_sticky_tail center yTail shift yScale positive yBound]
  have xLive : (xTail != 0) = true := bne_iff_ne.mpr (by omega)
  have yLive : (yTail != 0) = true := bne_iff_ne.mpr (by omega)
  rw [xLive, yLive]

private theorem log_bucket (center scale tail : Nat) (live : center ≠ 0)
    (bound : tail < 2^scale) :
    (center * 2^scale + tail).log2 = center.log2 + scale := by
  have a : 2^center.log2 ≤ center := (Nat.le_log2 live).1 (Nat.le_refl _)
  have b : center < 2^(center.log2 + 1) := (Nat.log2_lt live).1 (Nat.lt_succ_self _)
  have nz : center * 2^scale + tail ≠ 0 := by
    have base := Nat.mul_pos (Nat.pos_of_ne_zero live) (Nat.two_pow_pos scale)
    omega
  have lower := Nat.mul_le_mul_right (2^scale) a
  have upper := Nat.mul_le_mul_right (2^scale) (show center + 1 ≤ 2^(center.log2 + 1) by omega)
  rw [Nat.add_mul] at upper
  have high : center * 2^scale + tail < 2^(center.log2 + 1) * 2^scale := by omega
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.log2_lt nz).2
    rw [show (center.log2 + scale).succ = center.log2 + 1 + scale by omega, Nat.pow_add]
    exact high
  · apply (Nat.le_log2 nz).2
    rw [Nat.pow_add]
    omega

/-- Three low bits and an odd sticky representative are sufficient when the exact
    positive magnitude stays in an open bucket at least two guard bits wide. -/
theorem roundUnits_open_bucket (negative : Bool) (center xTail yTail scale : Nat)
    (wide : 52 < center.log2) (xPos : 0 < xTail) (yPos : 0 < yTail)
    (xBound : xTail < 2^scale) (yBound : yTail < 2^scale) :
    roundUnits negative (center * 2^scale + xTail) =
      roundUnits negative (center * 2^scale + yTail) := by
  have live : center ≠ 0 := by intro zero; simp [zero] at wide
  have lx := log_bucket center scale xTail live xBound
  have ly := log_bucket center scale yTail live yBound
  have xLive : center * 2^scale + xTail ≠ 0 := by omega
  have yLive : center * 2^scale + yTail ≠ 0 := by omega
  have xLarge := (Nat.le_log2 xLive).1 (show 52 ≤ (center * 2^scale + xTail).log2 by omega)
  have yLarge := (Nat.le_log2 yLive).1 (show 52 ≤ (center * 2^scale + yTail).log2 by omega)
  unfold roundUnits
  rw [if_neg (Nat.not_lt.mpr xLarge), if_neg (Nat.not_lt.mpr yLarge), lx, ly]
  rw [show center.log2 + scale - 52 = (center.log2 - 52) + scale by omega]
  dsimp only
  rw [nearest_open_bucket center (center.log2 - 52) scale scale xTail yTail (by omega)
    xPos yPos xBound yBound]

theorem roundUnits_odd_representative (negative : Bool) (center exactTail step : Nat)
    (room : 0 < step) (wide : 52 < center.log2)
    (positive : 0 < exactTail) (bounded : exactTail < 2^step) :
    roundUnits negative (center * 2^step + exactTail) =
      roundUnits negative ((center * 2 + 1) * 2^(step - 1)) := by
  have stepShape : 2^step = 2 * 2^(step - 1) := by
    rw [← Nat.pow_succ', show (step - 1).succ = step by omega]
  have mul : (center * 2 + 1) * 2^(step - 1) = center * 2^step + 2^(step - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← stepShape]
  rw [mul]
  apply roundUnits_open_bucket negative center exactTail (2^(step - 1)) step wide positive
    (Nat.two_pow_pos _) bounded
  rw [stepShape]
  have := Nat.two_pow_pos (step - 1)
  omega

def magnitude (subtract : Bool) (a b : Nat) : Nat := if subtract then a - b else a + b

/-- If alignment discards a nonzero tail, setting the guard lane's low bit
    selects the odd representative of the same open interval. This holds
    on each side of the larger operand, including the subtraction borrow. -/
theorem rounded_aligned_tail (negative subtract : Bool) (major quotient residue shift : Nat)
    (wide : 2^52 ≤ major) (small : quotient < 2^51)
    (range : 0 < shift) (live : 0 < residue) (tail : residue < 2^shift) :
    roundUnits negative (magnitude subtract (major * 4 * 2^shift) (quotient * 2^shift + residue)) =
      roundUnits negative (magnitude subtract (major * 8) (quotient * 2 + 1) * 2^(shift - 1)) := by
  cases subtract
  · let center := major * 4 + quotient
    have centerLarge : 52 < center.log2 := by
      have enough : 2^53 ≤ center := by dsimp [center]; omega
      have nz : center ≠ 0 := by omega
      exact (Nat.le_log2 nz).2 enough
    have hi : magnitude false (major * 4 * 2^shift) (quotient * 2^shift + residue) =
        center * 2^shift + residue := by
      unfold magnitude center
      rw [if_neg (by decide), Nat.add_mul, Nat.add_assoc]
    have lo : magnitude false (major * 8) (quotient * 2 + 1) = center * 2 + 1 := by
      unfold magnitude center
      rw [if_neg (by decide), Nat.add_mul]
      omega
    rw [hi, lo]
    exact roundUnits_odd_representative negative center residue shift range centerLarge live tail
  · let center := major * 4 - quotient - 1
    have centerLarge : 52 < center.log2 := by
      have enough : 2^53 ≤ center := by dsimp [center]; omega
      have nz : center ≠ 0 := by omega
      exact (Nat.le_log2 nz).2 enough
    have hi : magnitude true (major * 4 * 2^shift) (quotient * 2^shift + residue) =
        center * 2^shift + (2^shift - residue) := by
      unfold magnitude
      rw [if_pos rfl]
      have split : major * 4 = center + quotient + 1 := by dsimp [center]; omega
      rw [split, Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega
    have lo : magnitude true (major * 8) (quotient * 2 + 1) = center * 2 + 1 := by
      unfold magnitude center
      rw [if_pos rfl]
      omega
    rw [hi, lo]
    exact roundUnits_odd_representative negative center (2^shift - residue) shift range
      centerLarge (by omega) (by omega)

def stickyRight (n shift : Nat) : Nat :=
  let q := n / 2^shift
  if n % 2^shift = 0 then q else q ||| 1

theorem sticky_bit (n : Nat) : n ||| 1 = 2 * (n / 2) + 1 := by
  have div : (n ||| 1) / 2 = n / 2 := by rw [Nat.or_div_two]; simp
  have mod : (n ||| 1) % 2 = 1 := by rw [Nat.or_mod_two_eq_one]; simp
  have := Nat.mod_add_div (n ||| 1) 2
  omega

private theorem sticky_padded (minor k : Nat) :
    stickyRight (minor * 8) (k + 4) =
      let q := minor / 2^(k + 2)
      let r := minor % 2^(k + 2)
      q * 2 + if r = 0 then 0 else 1 := by
  let scale := 2^(k+1)
  let q := minor / (2*scale)
  let r := minor % (2*scale)
  have shape : 2^(k+4) = scale * 8 := by
    dsimp [scale]
    rw [show k + 4 = k + 1 + 3 by omega, Nat.pow_add]
  have twice : 2^(k+2) = 2*scale := by
    dsimp [scale]
    rw [show k + 2 = (k + 1).succ by omega, Nat.pow_succ']
  have batch := Nat.mod_add_div minor (2*scale)
  have batch' : minor = q * (2*scale) + r := by
    dsimp [q, r]
    rw [Nat.mul_comm (minor / (2 * scale)), Nat.add_comm, batch]
  have scaleLive : 0 < scale := Nat.two_pow_pos _
  have rem : r < 2*scale := Nat.mod_lt _ (Nat.mul_pos (by decide) scaleLive)
  unfold stickyRight
  dsimp only
  rw [shape, Nat.mul_div_mul_right _ _ (by decide), Nat.mul_mod_mul_right, twice]
  change (if minor % scale * 8 = 0 then minor / scale else minor / scale ||| 1) = _
  have low : minor / scale = q * 2 + r / scale := by
    conv => lhs; rw [batch']
    rw [← Nat.mul_assoc, Nat.add_comm, Nat.mul_comm (q*2) scale, Nat.add_mul_div_left _ _ scaleLive]
    omega
  have residue : minor % scale = r % scale := by
    conv => lhs; rw [batch']
    rw [← Nat.mul_assoc, Nat.add_comm, Nat.mul_comm (q*2) scale]
    simp
  change _ = q * 2 + if r = 0 then 0 else 1
  rw [low, residue]
  have rdiv : r / scale < 2 := by
    apply (Nat.div_lt_iff_lt_mul scaleLive).2
    omega
  by_cases h : r % scale = 0
  · have h' : r % scale * 8 = 0 := by rw [h]
    rw [if_pos h']
    have divmod := Nat.mod_add_div r scale
    rw [h, Nat.zero_add] at divmod
    by_cases zero : r = 0
    · rw [if_pos zero, zero, Nat.zero_div]
    · rw [if_neg zero]
      have nz : r / scale ≠ 0 := by
        intro eq
        rw [eq, Nat.mul_zero] at divmod
        exact zero divmod.symm
      rw [show r / scale = 1 from Nat.le_antisymm (Nat.le_of_lt_succ rdiv) (Nat.pos_of_ne_zero nz)]
  · have h' : r % scale * 8 ≠ 0 := Nat.mul_ne_zero h (by decide)
    have rLive : r ≠ 0 := by intro e; simp [e] at h
    rw [if_neg h', if_neg rLive, sticky_bit, Nat.add_comm (q*2), Nat.mul_comm q 2,
      Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt rdiv, Nat.zero_add]

private theorem magnitude_scale (subtract : Bool) (hi lo scale : Nat) :
    magnitude subtract (hi*scale) (lo*scale) = magnitude subtract hi lo * scale := by
  cases subtract <;> simp [magnitude, Nat.add_mul, Nat.sub_mul]

/-- Alignment for a difference of at least four exponents exactly preserves
    round-to-nearest/even, including the accrued inexact flag. -/
theorem rounded_aligned_far (negative subtract : Bool) (major minor k loScale : Nat)
    (majorBound : 2^52 ≤ major) (minorBound : minor < 2^53) :
    roundUnits negative (magnitude subtract (major * 2^(loScale + k + 4)) (minor * 2^loScale)) =
      roundUnits negative (magnitude subtract (major * 8) (stickyRight (minor * 8) (k + 4)) *
        2^(loScale + k + 1)) := by
  let q := minor / 2^(k+2)
  let r := minor % 2^(k+2)
  let d := loScale + k + 2
  have e : 2^(loScale + k + 4) = 4 * 2^d := by
    rw [show loScale + k + 4 = 2 + d by simp [d] <;> omega, Nat.pow_add]
  have tail : r < 2^(k+2) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have qSmall : q < 2^51 := by
    have q2 : q < 2^51 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (k+2))).2
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le minorBound (Nat.pow_le_pow_right (by decide) (by omega))
    exact q2
  have lo : minor * 2^loScale = q * 2^d + r * 2^loScale := by
    rw [show d = k + 2 + loScale by simp [d] <;> omega, Nat.pow_add, ← Nat.mul_assoc, ← Nat.add_mul,
      Nat.mul_comm q, Nat.add_comm]
    exact congrArg (· * 2^loScale) (Nat.mod_add_div minor (2^(k+2))).symm
  have width : loScale + k + 1 = d - 1 := by simp [d] <;> omega
  rw [e, ← Nat.mul_assoc, lo, sticky_padded, width]
  by_cases zero : r = 0
  · change _ = roundUnits negative (magnitude subtract (major * 8)
          (q * 2 + if r = 0 then 0 else 1) * 2^(d-1))
    rw [if_pos zero, Nat.add_zero, zero, Nat.zero_mul, Nat.add_zero, magnitude_scale]
    have two : 2^d = 2 * 2^(d-1) := by rw [← Nat.pow_succ', show (d-1).succ = d by simp [d] <;> omega]
    rw [two, ← Nat.mul_assoc]
    have eq := magnitude_scale subtract (major * 4) q 2
    rw [Nat.mul_assoc major 4 2] at eq
    rw [eq]
  · change _ = roundUnits negative (magnitude subtract (major * 8)
          (q * 2 + if r = 0 then 0 else 1) * 2^(d-1))
    rw [if_neg zero]
    apply rounded_aligned_tail negative subtract major q (r*2^loScale) d majorBound qSmall
    · dsimp [d]; omega
    · exact Nat.mul_pos (Nat.pos_of_ne_zero zero) (Nat.two_pow_pos _)
    · rw [show d = k + 2 + loScale by simp [d] <;> omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right tail (Nat.two_pow_pos _)

theorem rounded_aligned_near (negative subtract : Bool) (major minor distance hiScale : Nat)
    (near : distance ≤ 3) (room : 3 ≤ hiScale) :
    roundUnits negative (magnitude subtract (major * 2^hiScale) (minor * 2^(hiScale-distance))) =
      roundUnits negative (magnitude subtract (major * 8) (stickyRight (minor * 8) distance) *
        2^(hiScale - 3)) := by
  have factor : 8 = 2^(3-distance) * 2^distance := by
    rw [← Nat.pow_add, show 3 - distance + distance = 3 by omega]
  have padded : minor * 8 = (minor * 2^(3-distance)) * 2^distance := by
    conv => lhs; rw [factor]
    rw [Nat.mul_assoc]
  have high : 2^hiScale = 8 * 2^(hiScale-3) := by
    conv => lhs; rw [show hiScale = 3 + (hiScale-3) by omega, Nat.pow_add]
  have low : 2^(hiScale-distance) = 2^(3-distance) * 2^(hiScale-3) := by
    rw [← Nat.pow_add, show 3 - distance + (hiScale-3) = hiScale-distance by omega]
  have shift : stickyRight (minor * 8) distance = minor * 2^(3-distance) := by
    unfold stickyRight
    dsimp only
    rw [padded, Nat.mul_mod_left, if_pos rfl, Nat.mul_div_left _ (Nat.two_pow_pos _)]
  rw [shift, high, low, ← Nat.mul_assoc, ← Nat.mul_assoc, magnitude_scale]

theorem rounded_carry (negative : Bool) (padded scale : Nat) (carry : 2^56 ≤ padded) :
    roundUnits negative (padded * 2^scale) =
      roundUnits negative (stickyRight padded 1 * 2^(scale+1)) := by
  let center := padded / 4
  let tail := padded % 4
  have enough : 2^54 ≤ center := by
    apply (Nat.le_div_iff_mul_le (by decide)).2
    exact carry
  have live : center ≠ 0 := by omega
  have wide : 52 < center.log2 := (Nat.le_log2 live).2 (by omega : 2^53 ≤ center)
  have split : padded = center * 4 + tail := by
    dsimp [center, tail]
    rw [Nat.add_comm, Nat.mul_comm (padded / 4), Nat.mod_add_div]
  have low : tail < 4 := Nat.mod_lt _ (by decide)
  have p : 2^(scale + 2) = 4 * 2^scale := by
    rw [Nat.add_comm scale 2, Nat.pow_add]
  have q : padded * 2^scale = center * 2^(scale+2) + tail * 2^scale := by
    rw [p, ← Nat.mul_assoc, ← Nat.add_mul, ← split]
  have rep : stickyRight padded 1 = center * 2 + (if tail = 0 then 0 else 1) := by
    have half : padded / 2 = center * 2 + tail / 2 := by
      omega
    unfold stickyRight
    dsimp only
    change (if padded % 2 = 0 then padded / 2 else padded / 2 ||| 1) = _
    rw [half]
    by_cases even : padded % 2 = 0
    · rw [if_pos even]
      split <;> omega
    · rw [if_neg even, sticky_bit]
      have nz : tail ≠ 0 := by omega
      rw [if_neg nz, Nat.add_comm (center*2), Nat.mul_comm center 2,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt (by omega : tail / 2 < 2), Nat.zero_add]
  rw [q, rep]
  by_cases z : tail = 0
  · rw [if_pos z, Nat.add_zero, z, Nat.zero_mul, Nat.add_zero, p, Nat.pow_add]
    congr 1
    change center * (4 * 2^scale) = (center * 2) * (2^scale * 2)
    calc
      _ = center * (2 * (2 * 2^scale)) := congrArg (center * ·) (Nat.mul_assoc 2 2 _)
      _ = (center * 2) * (2 * 2^scale) := (Nat.mul_assoc _ _ _).symm
      _ = _ := congrArg (fun a => (center * 2) * a) (Nat.mul_comm _ _)
  · rw [if_neg z]
    have exp : scale + 1 = scale + 2 - 1 := by omega
    rw [exp]
    apply roundUnits_odd_representative negative center (tail * 2^scale) (scale+2) (by omega) wide
    · exact Nat.mul_pos (Nat.pos_of_ne_zero z) (Nat.two_pow_pos _)
    · rw [p]
      exact Nat.mul_lt_mul_of_pos_right low (Nat.two_pow_pos _)

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.roundUnits_odd_representative
