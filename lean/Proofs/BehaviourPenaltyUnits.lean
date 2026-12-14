import Proofs.BehaviourPenaltyRounding
import Reference.Decay

namespace Libp2p.BehaviourPenalty

set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

theorem decayRound_nearest (n k : Nat) :
    Libp2p.Decay.round n ((k : Int)) = nearest n k := by
  cases k with
  | zero => simp [Libp2p.Decay.round, nearest_zero]
  | succ k =>
    unfold Libp2p.Decay.round nearest
    simp only [show ¬ (((k + 1 : Nat) : Int)) ≤ 0 by omega, if_false, Int.toNat_natCast,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    simp only [show (2 * (n % 2^(k + 1)) = 2^(k + 1)) ↔ (2^(k + 1) = 2 * (n % 2^(k + 1))) from eq_comm]

theorem dyadicUnitsRound (negative : Bool) (n scale : Nat) :
    let d := Libp2p.Decay.roundProduct negative n ((scale : Int) - 1074)
    let b := roundUnits negative (n * 2^scale)
    d.1 = b.1 ∧ d.2.overflow = b.2.overflow ∧ d.2.inexact = b.2.inexact ∧
      d.2.underflow = b.2.underflow := by
  let power := (scale : Int) - 1074
  let u := n * 2^scale
  change (Libp2p.Decay.roundProduct negative n power).1 = (roundUnits negative u).1 ∧
    (Libp2p.Decay.roundProduct negative n power).2.overflow = (roundUnits negative u).2.overflow ∧
    (Libp2p.Decay.roundProduct negative n power).2.inexact = (roundUnits negative u).2.inexact ∧
    (Libp2p.Decay.roundProduct negative n power).2.underflow = (roundUnits negative u).2.underflow
  by_cases zero : n = 0
  · subst n
    simp [Libp2p.Decay.roundProduct, roundUnits, u]
    rfl
  have nz : u ≠ 0 := Nat.mul_ne_zero zero (Nat.ne_of_gt (Nat.two_pow_pos _))
  have log : u.log2 = n.log2 + scale := log2_scale zero scale
  have top : power + (n.log2 : Int) = (u.log2 : Int) - 1074 := by rw [log]; dsimp [power]; omega
  have quantum : max (-1074) (power + (n.log2 : Int) - 52) =
      ((u.log2 - 52 : Nat) : Int) - 1074 := by
    rw [top]
    by_cases h : 52 ≤ u.log2
    · rw [Int.max_eq_right (by omega)]
      omega
    · rw [Int.max_eq_left (by omega), show u.log2 - 52 = 0 by omega]
      rfl
  unfold Libp2p.Decay.roundProduct roundUnits
  rw [if_neg zero]
  dsimp only
  have raw : max (-1074) (power + Int.ofNat n.log2 - 52) =
      ((u.log2 - 52 : Nat) : Int) - 1074 := quantum
  simp only [raw]
  by_cases tiny : u < 2^52
  · have small : u.log2 < 52 := (Nat.log2_lt nz).2 tiny
    have shift : ((u.log2 - 52 : Nat) : Int) - 1074 - power = - (scale : Int) := by
      dsimp only [power]
      omega
    rw [if_pos tiny, shift]
    have exactValue : Libp2p.Decay.round n (-(scale : Int)) = (u, false) := by
      unfold Libp2p.Decay.round
      rw [if_pos (by omega)]
      simp [u]
    rw [exactValue]
    simp [show u.log2 - 52 = 0 by omega, tiny]
    rfl
  · have large : 52 ≤ u.log2 := (Nat.le_log2 nz).2 (by omega)
    let k := u.log2 - 52
    have scaled : Libp2p.Decay.round n ((k : Int) - 1074 - power) = nearest u k := by
      have e : (k : Int) - 1074 - power = (k : Int) - (scale : Int) := by dsimp [power]; omega
      rw [e]
      by_cases l : scale ≤ k
      · have h : (k : Int) - (scale : Int) = ((k - scale : Nat) : Int) := by omega
        rw [h, decayRound_nearest]
        have reduced := nearest_scale n (k - scale) scale
        rw [show k - scale + scale = k by omega] at reduced
        exact reduced.symm
      · unfold Libp2p.Decay.round
        rw [if_pos (by omega)]
        have abs : (-((k : Int) - (scale : Int))).toNat = scale - k := by omega
        rw [abs]
        have reduced := nearest_scale (n * 2^(scale - k)) 0 k
        rw [nearest_zero, Nat.zero_add, Nat.mul_assoc, ← Nat.pow_add,
          show scale - k + k = scale by omega] at reduced
        exact reduced.symm
    have exactQuantum : u.log2 - 52 = k := rfl
    rw [if_neg tiny, exactQuantum, scaled]
    have low : 2^52 ≤ (nearest u k).1 := by
      have lower := (Nat.le_log2 nz).1 (Nat.le_refl _)
      have exponent : u.log2 = 52 + k := by dsimp [k]; omega
      rw [exponent, Nat.pow_add] at lower
      have coeff : 2^52 ≤ u / 2^k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 lower
      exact Nat.le_trans coeff (Nat.le_add_right _ _)
    have high : (nearest u k).1 ≤ 2^53 := by
      have upper := (Nat.log2_lt nz).1 (Nat.lt_succ_self _)
      have exponent : u.log2.succ = 53 + k := by dsimp [k]; omega
      rw [exponent, Nat.pow_add] at upper
      have coeff : u / 2^k < 2^53 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 upper
      unfold nearest
      dsimp only
      split <;> omega
    have carry : (2^53 ≤ (nearest u k).1) ↔ (nearest u k).1 = 2^53 := by omega
    have powerBranch : ¬ ((k : Int) - 1074 = -1074 ∧ (nearest u k).1 < 2^52) := by omega
    have adjusted : (k : Int) - 1074 + (if (nearest u k).1 = 2^53 then 1076 else 1075) =
      ((k + (if (nearest u k).1 = 2^53 then 2 else 1) : Nat) : Int) := by split <;> omega
    have overflowCast (e : Nat) : (e : Int) ≥ 2047 ↔ e ≥ 2047 := by omega
    have nonTiny : power + Int.ofNat n.log2 ≠ -1023 := by
      change power + (n.log2 : Int) ≠ -1023
      rw [top]
      omega
    simp only [if_neg powerBranch, carry, adjusted, Int.toNat_natCast, overflowCast,
      nonTiny, false_and, decide_false, Bool.and_false]
    split <;> (split <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | contradiction)

theorem encode_positive (e f : Nat) (ex : e < 2048) (fx : f < 2^52) :
    let x := encode false e f
    sign x = false ∧ exponent x = e ∧ fraction x = f := by
  have bound : e * 2^52 + f < 2^63 := by omega
  have full : e * 2^52 + f < 2^64 := by omega
  have value : (encode false e f).toNat = e * 2^52 + f := by
    unfold encode
    simp only [Bool.false_eq_true, if_false, Nat.zero_add, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt full
  have signed : sign (encode false e f) = false := by
    rw [sign, BitVec.getLsbD, value]
    exact Nat.testBit_lt_two_pow bound
  refine ⟨signed, ?_, ?_⟩
  · rw [exponent, value, Nat.mul_comm e, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide)]
    simp only [Nat.div_eq_of_lt fx, Nat.zero_add, Nat.mod_eq_of_lt ex]
  · rw [fraction, value, Nat.mul_comm e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt fx]

theorem count_finite (count : Word) :
    let x := (roundedCount count).1
    sign x = false ∧ exponent x < 2047 ∧ (exponent x = 0 → x = 0#64) := by
  by_cases zero : count = 0#64
  · subst count
    decide +kernel
  have nz : count.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  have logBound : count.toNat.log2 < 64 := (Nat.log2_lt nz).2 count.isLt
  have precision := countPrecision nz
  rw [countValue nz]
  generalize result : countSignificand count.toNat = pair at precision ⊢
  obtain ⟨q, ix⟩ := pair
  dsimp only at precision ⊢
  let e := 1022 + count.toNat.log2 + if q = 2^53 then 2 else 1
  let f := (if q = 2^53 then q / 2 else q) - 2^52
  change sign (encode false e f) = false ∧ exponent (encode false e f) < 2047 ∧
    (exponent (encode false e f) = 0 → encode false e f = 0)
  have range : 0 < e ∧ e < 2047 := by dsimp only [e]; split <;> omega
  have fractionRange : f < 2^52 := by dsimp only [f]; split <;> omega
  obtain ⟨signEq, expEq, _⟩ := encode_positive e f (by omega) fractionRange
  rw [signEq, expEq]
  exact ⟨rfl, range.2, fun h => False.elim (by omega)⟩

theorem nearest_above_exact (m k δ : Nat) (small : 2 * δ < 2^k) :
    nearest (m * 2^k + δ) k = (m, δ != 0) := by
  let d := 2^k
  have pos : 0 < d := Nat.two_pow_pos _
  have tail : δ < d := by change 2 * δ < d at small; omega
  have div : (m * d + δ) / d = m := by
    rw [Nat.mul_comm m, Nat.add_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt tail, Nat.zero_add]
  have mod : (m * d + δ) % d = δ := by
    rw [Nat.mul_comm m, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt tail]
  have ne : 2 * δ ≠ d := fun h => (Nat.ne_of_lt small) h
  change (let q := (m*d + δ) / d
    let r := (m*d + δ) % d
    (q + if 2*r > d ∨ (2*r = d ∧ q % 2 = 1) then 1 else 0, r != 0)) = _
  simp [div, mod, ne]
  exact Nat.le_of_lt small

theorem nearest_below_exact (m k δ : Nat) (nonzero : 0 < m) (positive : 0 < δ)
    (small : 2 * δ < 2^k) :
    nearest (m * 2^k - δ) k = (m, true) := by
  let d := 2^k
  have pos : 0 < d := Nat.two_pow_pos _
  have tail : δ < d := by change 2 * δ < d at small; omega
  have hbase : m * d - δ = (m - 1) * d + (d - δ) := by
    have basis : m = m - 1 + 1 := by omega
    have exactBase : m * d = (m - 1) * d + d := by
      calc
        m * d = (m - 1 + 1) * d := congrArg (· * d) basis
        _ = (m - 1) * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have tailFit : d - δ < d := by omega
  have div : ((m - 1) * d + (d - δ)) / d = m - 1 := by
    rw [Nat.mul_comm (m - 1), Nat.add_comm, Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt tailFit, Nat.zero_add]
  have mod : ((m - 1) * d + (d - δ)) % d = d - δ := by
    rw [Nat.mul_comm (m - 1), Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt tailFit]
  change nearest (m * d - δ) k = (m, true)
  rw [hbase]
  change (let q := ((m-1)*d + (d-δ)) / d
    let r := ((m-1)*d + (d-δ)) % d
    (q + if 2*r > d ∨ (2*r = d ∧ q % 2 = 1) then 1 else 0, r != 0)) = _
  have roundUp : 2 * (d - δ) > d := by change 2 * δ < d at small; omega
  simp [div, mod, roundUp, Nat.ne_of_gt (by omega : d - δ > 0), show m - 1 + 1 = m by omega]

private theorem between_powers {n k : Nat} (positive : n ≠ 0) (low : 2^k ≤ n)
    (high : n < 2^(k+1)) : n.log2 = k := by
  have h1 := (Nat.le_log2 positive).2 low
  have h2 := (Nat.log2_lt positive).2 high
  omega

private theorem decoded_normal (negative : Bool) (n k q : Nat) (inexact : Bool)
    (scale : n.log2 = 52 + k) (positive : n ≠ 0)
    (quantized : nearest n k = (q, inexact)) (regular : q < 2^53) (bound : k < 2046) :
    roundUnits negative n = (encode negative (k+1) (q - 2^52), {inexact}) := by
  have normal : ¬ n < 2^52 := by
    rw [Nat.not_lt]
    apply (Nat.le_log2 positive).1
    omega
  rw [roundUnits, if_neg normal]
  dsimp only
  rw [scale, show 52 + k - 52 = k by omega, quantized]
  dsimp only
  simp [show q ≠ 2^53 by omega, show ¬ k + 1 ≥ 2047 by omega]

theorem normal_adjacent_upper (negative : Bool) (m k δ : Nat)
    (lower : 2^52 ≤ m) (upper : m < 2^53) (bound : k < 2046) (small : 2*δ < 2^k) :
    roundUnits negative (m * 2^k + δ) = (encode negative (k+1) (m - 2^52), {inexact := δ != 0}) := by
  let d := 2^k
  let n := m*d+δ
  have pos : 0 < d := Nat.two_pow_pos _
  have nz : n ≠ 0 := by unfold n; exact Nat.ne_of_gt (Nat.lt_of_lt_of_le
    (Nat.mul_pos (by omega) pos) (Nat.le_add_right _ _))
  have low : 2^(52+k) ≤ n := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right d lower) (Nat.le_add_right _ _)
  have high : n < 2^((52+k)+1) := by
    rw [show 52 + k + 1 = 53 + k by omega, Nat.pow_add]
    have basis : (m+1)*d ≤ 2^53*d := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at basis
    change n < 2^53 * d
    change 2*δ < d at small
    dsimp [n]
    omega
  exact decoded_normal negative n k m (δ != 0) (between_powers nz low high) nz
    (nearest_above_exact m k δ small) upper bound

theorem normal_adjacent_lower (negative : Bool) (m k δ : Nat)
    (lower : 2^52 ≤ m) (upper : m < 2^53) (bound : k < 2046) (positive : 0 < δ)
    (small : 4*δ < 2^k) :
    roundUnits negative (m * 2^k - δ) = (encode negative (k+1) (m - 2^52), {inexact := true}) := by
  let d := 2^k
  let n := m*d-δ
  have pos : 0 < d := Nat.two_pow_pos _
  have below : δ < d := by change 4*δ < d at small; omega
  have nz : n ≠ 0 := by
    have enough : d ≤ m*d := by
      have h := Nat.mul_le_mul_right d (show 1 ≤ m by omega)
      simpa only [Nat.one_mul] using h
    dsimp [n]
    omega
  by_cases power : m = 2^52
  · have kPositive : 0 < k := by
      apply Nat.pos_of_ne_zero
      intro kZero
      simp [kZero] at small
      omega
    let s := k - 1
    have succ : k = s + 1 := by dsimp [s]; omega
    have half : d = 2^s * 2 := by
      calc d = 2^(s+1) := congrArg (fun j : Nat => 2^j) succ
           _ = 2^s * 2 := Nat.pow_succ 2 s
    have adjust : m*d = (2^53)*2^s := by
      rw [power, half, Nat.mul_comm (2^s) 2, ← Nat.mul_assoc]
    have powerLo : 2^52 * 2^s ≤ n := by
      have belowHalf : δ < 2^s := by change 4*δ < d at small; omega
      have fact := Nat.mul_le_mul_right (2^s) (show (2^52 : Nat)+1 ≤ 2^53 by decide)
      rw [Nat.add_mul, Nat.one_mul] at fact
      change 2^52*2^s ≤ m*d-δ
      rw [adjust]
      omega
    have last : n < 2^((52+s)+1) := by
      rw [show 52+s+1 = 53+s by omega, Nat.pow_add]
      change m*d-δ < 2^53*2^s
      rw [adjust]
      exact Nat.sub_lt (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) positive
    have q : nearest n s = (2^53, true) := by
      change nearest (m*d-δ) s = _
      rw [adjust]
      exact nearest_below_exact (2^53) s δ (by decide) positive (by
        change 4*δ < d at small
        omega)
    rw [← Nat.pow_add] at powerLo
    have log := between_powers nz powerLo last
    have normal : ¬ n < 2^52 := by
      rw [Nat.not_lt]
      apply (Nat.le_log2 nz).1
      omega
    change roundUnits negative n = _
    rw [roundUnits, if_neg normal]
    dsimp only
    rw [log, show 52+s-52 = s by omega, q]
    dsimp only
    have adjustExp : s + 2 = k + 1 := by omega
    simp [adjustExp, show ¬ k+1 ≥ 2047 by omega, power]
  · have low : 2^(52+k) ≤ n := by
      rw [Nat.pow_add]
      have fact := Nat.mul_le_mul_right d (show (2^52 : Nat)+1 ≤ m by omega)
      rw [Nat.add_mul, Nat.one_mul] at fact
      change 2^52*d ≤ m*d-δ
      omega
    have high : n < 2^((52+k)+1) := by
      rw [show 52+k+1 = 53+k by omega, Nat.pow_add]
      apply Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      exact Nat.mul_lt_mul_of_pos_right upper pos
    exact decoded_normal negative n k m true (between_powers nz low high) nz
      (nearest_below_exact m k δ (by omega) positive (by omega)) upper bound

private theorem reconstructFields (w p d : Nat) (pPos : 0 < p) (dPos : 0 < d)
    (bound : w < p*d*2) :
    (if decide (w / (p*d) % 2 = 1) then p*d else 0) +
      (w/p%d)*p + w%p = w := by
  let q := w/p
  have div : w/(p*d) = q/d := (Nat.div_div_eq_div_mul w p d).symm
  have high : q/d < 2 := by
    rw [← div]
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos pPos dPos)).2
    simpa [Nat.mul_comm] using bound
  have scale : (if decide (q/d % 2 = 1) then p*d else 0) = p*d*(q/d) := by
    rw [Nat.mod_eq_of_lt high]
    have casesQ : q/d = 0 ∨ q/d = 1 := by
      rcases Nat.eq_zero_or_pos (q/d) with zero | pos
      · exact Or.inl zero
      · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ high) pos)
    rcases casesQ with zero | one
    · simp [zero]
    · simp [one]
  rw [div, scale]
  change p*d*(q/d) + (q%d)*p + w%p = w
  calc
    _ = w%p + p*(q%d + d*(q/d)) := by rw [Nat.mul_add, ← Nat.mul_assoc]; ac_rfl
    _ = w := by rw [Nat.mod_add_div, Nat.mod_add_div]

private theorem reconstructWord (w p d j : Nat) (pPos : 0 < p) (dPos : 0 < d)
    (place : 2^j = p*d) (bound : w < p*d*2) :
    (if w.testBit j then p*d else 0) + (w/p%d)*p + w%p = w := by
  rw [Nat.testBit_eq_decide_div_mod_eq, place]
  exact reconstructFields w p d pPos dPos bound

theorem encode_original (word : Word) :
    encode (sign word) (exponent word) (fraction word) = word :=
  (congrArg (BitVec.ofNat 64)
    (reconstructWord word.toNat 4503599627370496 2048 63 (by decide) (by decide)
      (by decide) word.isLt)).trans (BitVec.ofNat_toNat 64 word)

theorem roundUnits_original (word : Word) (finite : exponent word < 2047) :
    roundUnits (sign word) (units word) = (word, {}) := by
  have frac : fraction word < 2^52 := Nat.mod_lt _ (by decide)
  by_cases subnormal : exponent word = 0
  · have original : units word = fraction word := by simp [units, subnormal]
    rw [original, roundUnits_exact_subnormal frac]
    exact congrArg (fun x : Word => (x, ({} : Exceptions))) (subnormal ▸ encode_original word)
  · have exp : exponent word = (exponent word - 1) + 1 := by omega
    have nearest := normal_adjacent_upper (sign word) (2^52 + fraction word)
      (exponent word - 1) 0 (by omega) (by omega) (by omega) (Nat.two_pow_pos _)
    have raw : units word = (2^52 + fraction word) * 2^(exponent word - 1) := by simp [units, subnormal]
    rw [raw, ← Nat.add_zero ((2^52 + fraction word) * 2^(exponent word - 1)), nearest]
    have rest : 2^52 + fraction word - 2^52 = fraction word := by omega
    rw [rest, ← exp, encode_original]
    rfl

set_option exponentiation.threshold 2100 in
private theorem nearest_below_carry (n k max : Nat) (half : 2 * 2^(k - 1) = 2^k)
    (small : n < max * 2^k + 2^(k - 1)) : (nearest n k).1 < max + 1 := by
  let d := 2^k
  let q := n / d
  let r := n % d
  have remainder := Nat.mod_add_div n d
  have dpos : 0 < d := Nat.two_pow_pos _
  have half' : 2 * 2^(k - 1) = d := half
  have cap : n < (max + 1) * d := by
    rw [Nat.add_mul, Nat.one_mul]
    change n < max * d + 2^(k - 1) at small
    omega
  have qBound : q < max + 1 := (Nat.div_lt_iff_lt_mul dpos).2 cap
  have rBound : q = max → 2 * r < d := by
    intro last
    have nEQ : r + max * d = n := by
      rw [Nat.mul_comm]
      exact last ▸ remainder
    change n < max * d + 2^(k - 1) at small
    omega
  change q + (if 2 * r > d ∨ (2 * r = d ∧ q % 2 = 1) then 1 else 0) < max + 1
  by_cases last : q = max
  · rw [if_neg (by have := rBound last; omega)]
    omega
  · split <;> omega

set_option exponentiation.threshold 2100 in
theorem roundUnits_below_overflow (negative : Bool) (n : Nat)
    (safe : n < (2^53 - 1) * 2^2045 + 2^2044) :
    (roundUnits negative n).2.overflow = false := by
  by_cases tiny : n < 2^52
  · rw [roundUnits_exact_subnormal tiny]
  have nz : n ≠ 0 := by omega
  have large : 52 ≤ n.log2 := (Nat.le_log2 nz).2 (by omega)
  have before : n < 2^2098 := by
    have constant : (2^53 - 1) * 2^2045 + 2^2044 < 2^2098 := by decide +kernel
    exact Nat.lt_trans safe constant
  have logBound : n.log2 < 2098 := (Nat.log2_lt nz).2 before
  let shift := n.log2 - 52
  have uncrossed : shift + (if (nearest n shift).1 = 2^53 then 2 else 1) < 2047 := by
    by_cases top : shift = 2045
    · have half : 2 * 2^(2045 - 1) = 2^2045 := by
        calc
          2 * 2^(2045 - 1) = 2^2044 * 2 := Nat.mul_comm _ _
          _ = 2^2045 := (Nat.pow_succ 2 2044).symm
      have carryBound := nearest_below_carry n 2045 (2^53 - 1) half safe
      have cap : (2^53 - 1) + 1 = 2^53 := by decide +kernel
      have noCarry : (nearest n 2045).1 ≠ 2^53 := by rw [cap] at carryBound; omega
      simp only [top, noCarry, if_false]
      decide +kernel
    · have low : shift < 2045 := by dsimp [shift] at *; omega
      split <;> omega
  unfold roundUnits
  rw [if_neg tiny]
  dsimp only
  rw [if_neg (Nat.not_le.mpr uncrossed)]

end Libp2p.BehaviourPenalty
