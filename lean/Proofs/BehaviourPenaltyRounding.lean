import Reference.BehaviourPenalty
import Init.Omega

namespace Libp2p.BehaviourPenalty

theorem quotient_half (q r d : Nat) (nonzero : 0 < d) (even : d % 2 = 0) (rem : r < d) :
    (r + (d - 1) / 2 + q % 2) / d =
      if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then 1 else 0 := by
  have parity : q % 2 < 2 := Nat.mod_lt _ (by decide)
  have half : (d - 1) / 2 < d := by omega
  have total : r + (d - 1) / 2 + q % 2 < 2 * d := by omega
  by_cases rounded : 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1)
  · rw [if_pos rounded]
    apply (Nat.div_eq_iff nonzero).2
    omega
  · rw [if_neg rounded]
    apply Nat.div_eq_of_lt
    omega

theorem round_even_shift {n k : Nat} (positive : 0 < k) :
    (nearest n k).1 =
      (n + (2^k - 1) / 2 + (n / 2^k) % 2) / 2^k := by
  let d := 2^k
  have hd : 0 < d := Nat.two_pow_pos _
  have divmod : n % d + d * (n / d) = n := Nat.mod_add_div n d
  have rewrite : n + (d - 1) / 2 + n / d % 2 =
      (n % d + (d - 1) / 2 + n / d % 2) + (n / d) * d := by
    have h := divmod
    rw [Nat.mul_comm d (n / d)] at h
    omega
  change n / d + (if 2 * (n % d) > d ∨ (2 * (n % d) = d ∧ n / d % 2 = 1) then 1 else 0) = _
  have even : d % 2 = 0 := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [d, Nat.pow_succ]
  change _ = (n + (d - 1) / 2 + n / d % 2) / d
  rw [rewrite, Nat.mul_comm (n / d) d, Nat.add_mul_div_left _ _ hd,
    quotient_half _ _ _ hd even (Nat.mod_lt _ hd)]
  omega

theorem nearest_scale (n k m : Nat) :
    nearest (n * 2^m) (k + m) = nearest n k := by
  have pos : 0 < 2^m := Nat.two_pow_pos _
  have div : n * 2^m / (2^k * 2^m) = n / 2^k := Nat.mul_div_mul_right n (2^k) pos
  have mod : n * 2^m % (2^k * 2^m) = n % 2^k * 2^m := Nat.mul_mod_mul_right _ _ _
  have lt : 2^k * 2^m < 2 * (n % 2^k * 2^m) ↔ 2^k < 2 * (n % 2^k) := by
    rw [← Nat.mul_assoc, Nat.mul_lt_mul_right pos]
  have eq : 2 * (n % 2^k * 2^m) = 2^k * 2^m ↔ 2 * (n % 2^k) = 2^k := by
    rw [← Nat.mul_assoc, Nat.mul_left_inj (Nat.ne_of_gt pos)]
  simp [nearest, Nat.pow_add, div, mod, lt, eq]
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne, Nat.mul_eq_zero]

theorem log2_scale {n : Nat} (nonzero : n ≠ 0) (scale : Nat) :
    (n * 2^scale).log2 = n.log2 + scale := by
  have positive := Nat.two_pow_pos scale
  have nonzero' : n * 2^scale ≠ 0 := Nat.mul_ne_zero nonzero (Nat.ne_of_gt positive)
  have low := (Nat.le_log2 nonzero).1 (Nat.le_refl n.log2)
  have high := (Nat.log2_lt nonzero).1 (Nat.lt_succ_self n.log2)
  apply Nat.le_antisymm
  · apply Nat.lt_succ_iff.mp
    apply (Nat.log2_lt nonzero').2
    rw [show (n.log2 + scale).succ = n.log2.succ + scale by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right high positive
  · apply (Nat.le_log2 nonzero').2
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ low

theorem countQuantum {count : Word} (nonzero : count.toNat ≠ 0) :
    (count.toNat * 2^1074).log2 - 52 = 1022 + count.toNat.log2 := by
  rw [log2_scale nonzero]
  omega

theorem countRange {count : Word} (nonzero : count.toNat ≠ 0) :
    ¬ count.toNat * 2^1074 < 2^52 := by
  have enough : 52 ≤ (count.toNat * 2^1074).log2 := by
    rw [log2_scale nonzero]
    omega
  have nonzero' : count.toNat * 2^1074 ≠ 0 :=
    Nat.mul_ne_zero nonzero (Nat.ne_of_gt (Nat.two_pow_pos _))
  exact Nat.not_lt.mpr ((Nat.le_log2 nonzero').1 enough)

/-- The production conversion rounds the count after normalizing its leading bit
    to bit 63, leaving eleven low bits for the rounding decision. -/
theorem normalizedCount {count : Word} (nonzero : count.toNat ≠ 0) :
    nearest (count.toNat * 2^1074) ((count.toNat * 2^1074).log2 - 52) =
    nearest (count.toNat * 2^(63 - count.toNat.log2)) 11 := by
  have top : count.toNat.log2 ≤ 63 := by
    apply Nat.lt_succ_iff.mp
    exact (Nat.log2_lt nonzero).2 count.isLt
  have split : 1074 = (63 - count.toNat.log2) + (1011 + count.toNat.log2) := by omega
  rw [countQuantum nonzero]
  have factor : count.toNat * 2^1074 =
      (count.toNat * 2^(63 - count.toNat.log2)) * 2^(1011 + count.toNat.log2) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, ← split]
  rw [factor]
  rw [show 1022 + count.toNat.log2 = 11 + (1011 + count.toNat.log2) by omega]
  exact nearest_scale _ _ _

def halfJam (n : Nat) : Nat := n / 2 + if n % 4 = 1 then 1 else 0

/-- The signed half of a high-half unsigned count rounds as if the original
    count had been rounded directly. The inexact exception agrees as well. -/
theorem halfJam_nearest (n : Nat) : nearest (halfJam n) 10 = nearest n 11 := by
  have divide : halfJam n / 1024 = n / 2048 := by
    unfold halfJam
    split <;> omega
  have lower : 2 * (halfJam n % 1024) < 1024 ↔ 2 * (n % 2048) < 2048 := by
    unfold halfJam
    split <;> omega
  have tie : 2 * (halfJam n % 1024) = 1024 ↔ 2 * (n % 2048) = 2048 := by
    unfold halfJam
    split <;> omega
  have upper : 1024 < 2 * (halfJam n % 1024) ↔ 2048 < 2 * (n % 2048) := by
    omega
  have exactness : halfJam n % 1024 = 0 ↔ n % 2048 = 0 := by
    unfold halfJam
    split <;> omega
  change (halfJam n / 1024 +
      (if 1024 < 2 * (halfJam n % 1024) ∨
        (2 * (halfJam n % 1024) = 1024 ∧ halfJam n / 1024 % 2 = 1) then 1 else 0),
      halfJam n % 1024 != 0) =
    (n / 2048 + (if 2048 < 2 * (n % 2048) ∨
        (2 * (n % 2048) = 2048 ∧ n / 2048 % 2 = 1) then 1 else 0), n % 2048 != 0)
  simp only [divide, upper, tie]
  apply congrArg (Prod.mk _)
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  exact not_congr exactness

/-- The error below the retained bits can affect a final rounding decision
    only at a midpoint, and it makes a would-be exact result inexact. -/
def nearestSticky (n shift : Nat) (sticky : Bool) : Nat × Bool :=
  let d := 2^shift
  let q := n / d
  let r := n % d
  (q + if 2 * r > d ∨ (2 * r = d ∧ (sticky = true ∨ q % 2 = 1)) then 1 else 0,
    (r != 0) || sticky)

theorem nearest_sticky_tail (n tail k discarded : Nat)
    (positive : 0 < k) (bound : tail < 2^discarded) :
    nearest (n * 2^discarded + tail) (k + discarded) = nearestSticky n k (tail != 0) := by
  let d := 2^k
  let scale := 2^discarded
  let q := n / d
  let r := n % d
  have scalePositive : 0 < scale := Nat.two_pow_pos _
  have dPositive : 0 < d := Nat.two_pow_pos _
  have rBound : r < d := Nat.mod_lt _ dPositive
  have dEven : d % 2 = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [d, Nat.pow_succ]
  let remainder := r * scale + tail
  have remBound : remainder < d * scale := by
    have finish := Nat.mul_le_mul_right scale (show r + 1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul] at finish
    change r * scale + tail < d * scale
    change tail < scale at bound
    omega
  have representation : n * scale + tail = remainder + q * (d * scale) := by
    have decompose : n = r + q * d := by
      simpa [q, r, Nat.mul_comm] using (Nat.mod_add_div n d).symm
    calc
      n * scale + tail = (r + q * d) * scale + tail :=
        congrArg (fun m => m * scale + tail) decompose
      _ = remainder + q * (d * scale) := by
        simp [remainder, Nat.add_mul, Nat.mul_assoc, Nat.add_right_comm]
  have denomPositive := Nat.mul_pos dPositive scalePositive
  have div : (n * scale + tail) / (d * scale) = q := by
    rw [representation, Nat.mul_comm q, Nat.add_mul_div_left _ _ denomPositive,
      Nat.div_eq_of_lt remBound, Nat.zero_add]
  have mod : (n * scale + tail) % (d * scale) = remainder := by
    rw [representation, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt remBound]
  have doubleRem : 2 * remainder = (2 * r) * scale + 2 * tail := by
    simp [remainder, Nat.mul_add, Nat.mul_assoc]
  have tiny : 2 * tail < 2 * scale := by change tail < scale at bound; omega
  have low (below : 2 * r < d) : 2 * remainder < d * scale := by
    have gap : 2 * r + 2 ≤ d := by omega
    have stretch := Nat.mul_le_mul_right scale gap
    rw [Nat.add_mul] at stretch
    rw [doubleRem]
    omega
  have high (above : d < 2 * r) : d * scale < 2 * remainder := by
    have stretch := Nat.mul_lt_mul_of_pos_right above scalePositive
    rw [doubleRem]
    omega
  have middle (mid : 2 * r = d) : 2 * remainder = d * scale + 2 * tail := by
    rw [doubleRem, mid]
  have inexact : (remainder != 0) = ((r != 0) || (tail != 0)) := by
    apply Bool.eq_iff_iff.mpr
    by_cases zero : r = 0 <;> simp [remainder, Nat.mul_eq_zero, Nat.ne_of_gt scalePositive, zero]
  have decision :
      (2 * remainder > d * scale ∨ 2 * remainder = d * scale ∧ q % 2 = 1) ↔
      (2 * r > d ∨ 2 * r = d ∧ ((tail != 0) = true ∨ q % 2 = 1)) := by
    rcases Nat.lt_trichotomy (2 * r) d with below | mid | above
    · have h := low below
      simp [Nat.not_lt.mpr (Nat.le_of_lt below), Nat.not_lt.mpr (Nat.le_of_lt h),
        Nat.ne_of_lt h, Nat.ne_of_lt below]
    · rw [middle mid]
      simp [mid, bne_iff_ne]
      omega
    · have h := high above
      simp [above, h]
  unfold nearest nearestSticky
  rw [Nat.pow_add]
  apply Prod.ext
  · change (n * scale + tail) / (d * scale) +
      (if 2 * ((n * scale + tail) % (d * scale)) > d * scale ∨
         2 * ((n * scale + tail) % (d * scale)) = d * scale ∧
           (n * scale + tail) / (d * scale) % 2 = 1 then 1 else 0) =
       q + (if 2*r > d ∨ 2*r = d ∧ ((tail != 0) = true ∨ q % 2 = 1) then 1 else 0)
    simp only [div, mod, decision]
  · change ((n * scale + tail) % (d * scale) != 0) = ((r != 0) || (tail != 0))
    rw [mod, inexact]

/-- Conversion expressed at the count's own leading bit rather than in
    units of the least subnormal. -/
def countSignificand (count : Nat) : Nat × Bool :=
  if count.log2 ≤ 52 then (count * 2^(52 - count.log2), false)
  else nearest count (count.log2 - 52)

theorem scaledCountSignificand {count : Word} (nonzero : count.toNat ≠ 0) :
    nearest (count.toNat * 2^1074) ((count.toNat * 2^1074).log2 - 52) =
      countSignificand count.toNat := by
  rw [countQuantum nonzero]
  unfold countSignificand
  split
  · rename_i fits
    have scale : 1074 = (52 - count.toNat.log2) + (1022 + count.toNat.log2) := by omega
    have factor : count.toNat * 2^1074 =
        (count.toNat * 2^(52 - count.toNat.log2)) * 2^(1022 + count.toNat.log2) := by
      rw [Nat.mul_assoc, ← Nat.pow_add, ← scale]
    rw [factor]
    have result := nearest_scale (count.toNat * 2^(52 - count.toNat.log2)) 0 (1022 + count.toNat.log2)
    simpa only [Nat.zero_add, nearest_zero] using result
  · rename_i tooWide
    have scale : 1022 + count.toNat.log2 = (count.toNat.log2 - 52) + 1074 := by omega
    rw [scale, nearest_scale]

theorem countPrecision {count : Word} (nonzero : count.toNat ≠ 0) :
    2^52 ≤ (countSignificand count.toNat).1 ∧
      (countSignificand count.toNat).1 ≤ 2^53 := by
  have lower := (Nat.le_log2 nonzero).1 (Nat.le_refl count.toNat.log2)
  have upper := (Nat.log2_lt nonzero).1 (Nat.lt_succ_self count.toNat.log2)
  unfold countSignificand
  by_cases fits : count.toNat.log2 ≤ 52
  · rw [if_pos fits]
    dsimp only
    have minPow : count.toNat.log2 + (52 - count.toNat.log2) = 52 := by omega
    have maxPow : (count.toNat.log2 + 1) + (52 - count.toNat.log2) = 53 := by omega
    constructor
    · simpa [← Nat.pow_add, minPow] using
        (Nat.mul_le_mul_right (2^(52 - count.toNat.log2)) lower)
    · exact Nat.le_of_lt (by
        simpa [← Nat.pow_add, maxPow] using
          (Nat.mul_lt_mul_of_pos_right upper (Nat.two_pow_pos (52 - count.toNat.log2))))
  · rw [if_neg fits]
    let k := count.toNat.log2 - 52
    let q := count.toNat / 2^k
    have minPow : 52 + k = count.toNat.log2 := by dsimp [k]; omega
    have maxPow : 53 + k = count.toNat.log2 + 1 := by dsimp [k]; omega
    have quotientLow : 2^52 ≤ q := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).2
      rwa [← Nat.pow_add, minPow]
    have quotientHigh : q < 2^53 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).2
      rwa [← Nat.pow_add, maxPow]
    change 2^52 ≤ q + (if _ then 1 else 0) ∧ q + (if _ then 1 else 0) ≤ 2^53
    split <;> omega

theorem countValue {count : Word} (nonzero : count.toNat ≠ 0) :
    roundedCount count =
      let (sig, inexact) := countSignificand count.toNat
      let carry := sig = 2^53
      (encode false
        (1022 + count.toNat.log2 + if carry then 2 else 1)
        ((if carry then sig / 2 else sig) - 2^52), {inexact}) := by
  unfold roundedCount roundUnits
  rw [if_neg (countRange nonzero)]
  dsimp only
  rw [scaledCountSignificand nonzero, countQuantum nonzero]
  have bits : count.toNat.log2 < 64 := (Nat.log2_lt nonzero).2 count.isLt
  generalize h : countSignificand count.toNat = pair
  obtain ⟨q, inexact⟩ := pair
  dsimp only
  rw [if_neg]
  split <;> omega

theorem halfJam_bits (x : Word) :
    ((x >>> (1 : Nat)) ||| (x &&& 1#64)).toNat = halfJam x.toNat := by
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_and]
  change (x.toNat >>> 1) ||| (x.toNat &&& 1) = halfJam x.toNat
  rw [Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.one_and_eq_mod_two]
  change x.toNat / 2 ||| x.toNat % 2 = _
  let n := x.toNat
  change n / 2 ||| n % 2 = halfJam n
  have quotient : (n / 2 ||| n % 2) / 2 = n / 4 := by
    rw [Nat.or_div_two, show n % 2 / 2 = 0 by omega, Nat.or_zero]
    omega
  have parity : ((n / 2 ||| n % 2) % 2 = 1) ↔ n % 4 ≠ 0 := by
    rw [Nat.or_mod_two_eq_one]
    omega
  have split := Nat.mod_add_div (n / 2 ||| n % 2) 2
  rw [quotient] at split
  unfold halfJam
  have remainder := Nat.mod_lt (n / 2 ||| n % 2) (show 0 < 2 by decide)
  by_cases h : n % 4 = 0
  · have zero : (n / 2 ||| n % 2) % 2 = 0 := by omega
    rw [zero] at split
    rw [if_neg (by omega)]
    omega
  · have one := parity.mpr h
    rw [one] at split
    split <;> omega

theorem halfJam_nonnegative (x : Word) :
    halfJam x.toNat < 2^63 := by
  have fits := x.isLt
  unfold halfJam
  split <;> omega

end Libp2p.BehaviourPenalty
