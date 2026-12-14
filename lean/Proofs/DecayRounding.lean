import Reference.Decay
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Bitwise.Lemmas

namespace Libp2p.Decay

/-- A positive right shift can be rounded using its guard bit and the OR of
    all lower discarded bits. The rounded integer and inexact flag are exact. -/
theorem round_guard_sticky (coefficient shift : Nat) (positive : 0 < shift) :
    round coefficient (Int.ofNat shift) =
      let whole := coefficient >>> shift
      let guard := ((coefficient >>> (shift - 1)) &&& 1) != 0
      let sticky := (coefficient &&& ((1 <<< (shift - 1)) - 1)) != 0
      (whole + if guard && (sticky || (whole &&& 1 != 0)) then 1 else 0, guard || sticky) := by
  have shiftEq : shift = (shift - 1) + 1 := by omega
  let unit := 2 ^ (shift - 1)
  have p : 0 < unit := Nat.two_pow_pos _
  have twice : 2 ^ shift = unit * 2 := by
    change 2 ^ shift = 2 ^ (shift - 1) * 2
    exact (congrArg (fun n => 2 ^ n) shiftEq).trans (Nat.pow_succ _ _)
  have intPositive : ¬ Int.ofNat shift ≤ 0 := by exact Int.not_le.mpr (Int.ofNat_lt.mpr positive)
  have toNat : (Int.ofNat shift).toNat = shift := rfl
  simp only [round, if_neg intPositive, toNat, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, twice]
  let remainder := coefficient % (unit * 2)
  let low := coefficient % unit
  let bit := coefficient / unit % 2
  let whole := coefficient / (unit * 2)
  change (whole + (if (unit * 2 < 2 * remainder || (unit * 2 == 2 * remainder && whole % 2 == 1)) = true
      then 1 else 0), remainder != 0) =
    (whole + (if ((bit != 0) && ((low != 0) || whole % 2 != 0)) = true
      then 1 else 0), (bit != 0) || (low != 0))
  have cover : low + unit * bit = remainder := by
    dsimp only [low, bit, remainder]
    rw [← Nat.mod_mul_right_div_self coefficient unit 2, ← Nat.mod_mul_right_mod coefficient unit 2]
    exact Nat.mod_add_div _ _
  have small : bit < 2 := Nat.mod_lt _ (by decide)
  have tight : low < unit := Nat.mod_lt _ p
  have parity : whole % 2 < 2 := Nat.mod_lt _ (by decide)
  have guard : bit = 0 ∨ bit = 1 := by omega
  have bounds : whole % 2 = 0 ∨ whole % 2 = 1 := by omega
  rcases guard with h | h <;> rcases bounds with even | odd
  · simp only [h, Nat.mul_zero, Nat.add_zero] at cover
    have lt : ¬ unit * 2 < 2 * remainder := by omega
    have neq : unit * 2 ≠ 2 * remainder := by omega
    simp [lt, neq, h, cover]
  · simp only [h, Nat.mul_zero, Nat.add_zero] at cover
    have lt : ¬ unit * 2 < 2 * remainder := by omega
    have neq : unit * 2 ≠ 2 * remainder := by omega
    simp [lt, neq, h, cover]
  · simp only [h, Nat.mul_one] at cover
    have nz : remainder ≠ 0 := by omega
    have lt : unit * 2 < 2 * remainder ↔ low ≠ 0 := by omega
    simp [lt, even, h, nz]
  · simp only [h, Nat.mul_one] at cover
    have nz : remainder ≠ 0 := by omega
    have lt : unit * 2 < 2 * remainder ↔ low ≠ 0 := by omega
    have eq : unit * 2 = 2 * remainder ↔ low = 0 := by omega
    by_cases zero : low = 0 <;> simp [lt, eq, odd, h, nz, zero]

end Libp2p.Decay
