import Proofs.DecayRounding
import X86.SoftFloat

namespace Libp2p.Decay.X86_64

open X86.SoftFloat

/-- Both algorithms round the same exact quotient. Clamping the x86 model's
    discard count leaves the nearest-even quotient and inexact bit unchanged. -/
theorem roundedAt (coefficient : Nat) (nonzero : coefficient ≠ 0)
    (shift : Int) (negative : Bool) :
    let (q, r, half) := shiftOut coefficient shift
    (if roundsUp 0 negative q r half then q + 1 else q, r != 0) =
      round coefficient shift := by
  unfold shiftOut round
  dsimp only
  by_cases left : shift ≤ 0
  · rw [if_pos left, if_pos left]
    have abs : shift.natAbs = (-shift).toNat := by omega
    simp [roundsUp, Nat.shiftLeft_eq, abs]
  · rw [if_neg left, if_neg left]
    let n := shift.toNat
    let limit := coefficient.log2 + 2
    have npos : 0 < n := by dsimp only [n]; omega
    change (let (q, r, half) :=
      (coefficient >>> min n limit, coefficient % 2^(min n limit), 2^(min n limit - 1))
      (if roundsUp 0 negative q r half then q + 1 else q, r != 0)) = _
    by_cases exactShift : n ≤ limit
    · rw [Nat.min_eq_left exactShift]
      dsimp only
      rw [Nat.shiftRight_eq_div_pow]
      have twiceHalf : 2^n = 2 * 2^(n - 1) := by
        have split : n = 1 + (n - 1) := by omega
        calc
          2^n = 2^(1 + (n-1)) := congrArg (fun k : Nat => 2^k) split
          _ = 2 * 2^(n-1) := by rw [Nat.pow_add]
      let q := coefficient / 2^n
      let r := coefficient % 2^n
      let h := 2^(n - 1)
      have mul : 2^n = 2 * h := twiceHalf
      have pos : h > 0 := Nat.two_pow_pos _
      change (if roundsUp 0 negative q r h then q + 1 else q, r != 0) =
        (q + if 2^n < 2*r || (2^n == 2*r && q % 2 == 1) then 1 else 0, r != 0)
      rw [mul]
      have lt : decide (2*h < 2*r) = decide (h < r) := by
        simp only [decide_eq_decide]
        omega
      have eq : (2*h == 2*r) = (r == h) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        omega
      simp only [lt, eq, roundsUp, beq_self_eq_true, if_true]
      by_cases zero : r = 0
      · simp [zero, show ¬ h < 0 by omega, show 0 ≠ h by omega]
      · by_cases inc : (decide (h < r) || (r == h && q % 2 == 1)) = true
        · simp [zero, inc]
        · cases e : (decide (h < r) || (r == h && q % 2 == 1)) <;> simp_all
    · have limitLe : limit ≤ n := by omega
      rw [Nat.min_eq_right limitLe]
      dsimp only
      have c_lt_limit_half : coefficient < 2^(limit - 1) :=
        (Nat.log2_lt nonzero).mp (by dsimp only [limit]; omega)
      have c_lt_limit : coefficient < 2^limit := by
        exact Nat.lt_of_lt_of_le c_lt_limit_half (Nat.pow_le_pow_right (by decide) (by omega))
      have c_lt_n_half : coefficient < 2^(n - 1) := by
        exact Nat.lt_of_lt_of_le c_lt_limit_half (Nat.pow_le_pow_right (by decide) (by omega))
      have c_lt_n : coefficient < 2^n := by
        exact Nat.lt_of_lt_of_le c_lt_n_half (Nat.pow_le_pow_right (by decide) (by omega))
      have twiceHalf : 2^n = 2 * 2^(n - 1) := by
        have split : n = 1 + (n - 1) := by omega
        calc
          2^n = 2^(1 + (n-1)) := congrArg (fun k : Nat => 2^k) split
          _ = 2 * 2^(n-1) := by rw [Nat.pow_add]
      change (if roundsUp 0 negative (coefficient >>> limit) (coefficient % 2^limit)
          (2^(limit-1)) then coefficient >>> limit + 1 else coefficient >>> limit, _) =
        (coefficient / 2^n + if 2^n < 2 * (coefficient % 2^n) ||
          (2^n == 2 * (coefficient % 2^n) && coefficient / 2^n % 2 == 1) then 1 else 0, _)
      simp [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt c_lt_limit, Nat.mod_eq_of_lt c_lt_limit,
        Nat.div_eq_of_lt c_lt_n, Nat.mod_eq_of_lt c_lt_n, roundsUp,
        show ¬ 2^(limit-1) < coefficient by omega,
        show ¬ 2^n < 2 * coefficient by omega]
      change (coefficient != 0) = (coefficient % 2^n != 0)
      rw [Nat.mod_eq_of_lt c_lt_n]

end Libp2p.Decay.X86_64
