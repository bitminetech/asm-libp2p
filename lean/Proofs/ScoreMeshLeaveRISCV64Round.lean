import Proofs.BehaviourPenaltyRISCV64Finish
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


/-- The integer carried through alignment and normalization is in eighths
    of a significand unit. The witness is in least-subnormal units. -/
def Represents (n e u : Nat) := n * 2^e = u * 8

def rounded (n : Nat) := (n + 3 + n / 8 % 2) / 8

def assemble (neg : Bool) (n e : Nat) : Word × Exceptions :=
  let payload := e * 2^52 + rounded n
  if payload ≥ 2047 * 2^52 then
    (encode neg 2047 0, {overflow := true, inexact := true})
  else (encode neg 0 payload, {inexact := n % 8 != 0})

theorem pack (neg : Bool) {n e u : Nat} (rep : Represents n e u)
    (low : 2^55 ≤ n ∨ e = 0) (high : n < 2^56) :
    roundUnits neg u = assemble neg n e := by
  unfold Represents at rep
  by_cases sub : n < 2^55
  · have h : e = 0 := by omega
    subst e
    simp only [Nat.pow_zero, Nat.mul_one] at rep
    have tiny : u < 2^52 := by omega
    have exactValue : rounded n = u := by unfold rounded; omega
    have rem : n % 8 = 0 := by omega
    rw [roundUnits_exact_subnormal tiny]
    simp only [assemble, Nat.zero_mul, Nat.zero_add, exactValue, rem, bne_self_eq_false,
      if_neg (by omega : ¬u ≥ 2047 * 2^52)]
  have log : n.log2 = 55 := by
    have nz : n ≠ 0 := by omega
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.log2_lt nz).2 high)) ((Nat.le_log2 nz).2 (by omega))
  have pu := Nat.two_pow_pos e
  have unz : u ≠ 0 := by
    have h := Nat.mul_le_mul_left n (show 1 ≤ 2^e by omega)
    omega
  have hlog := congrArg Nat.log2 rep
  change (n * 2^e).log2 = (u * 2^3).log2 at hlog
  rw [log2_scale (by omega : n ≠ 0), log2_scale unz, log] at hlog
  have large := (Nat.le_log2 unz).1 (by omega : 52 ≤ u.log2)
  have quantum : u.log2 - 52 = e := by omega
  have align : nearest u e = nearest n 3 := by
    rw [← nearest_scale u e 3, ← nearest_scale n 3 e, Nat.add_comm e 3]
    exact congrArg (fun k => nearest k (3+e)) rep.symm
  have even := round_even_shift (n := n) (k := 3) (by decide)
  change (nearest n 3).1 = rounded n at even
  have pair : nearest n 3 = (rounded n, n % 8 != 0) :=
    Prod.ext even rfl
  have lo : 2^52 ≤ rounded n := by unfold rounded; omega
  have hi : rounded n ≤ 2^53 := by unfold rounded; omega
  unfold roundUnits assemble
  rw [if_neg (Nat.not_lt.mpr large), quantum]
  dsimp only
  rw [align, pair]
  dsimp only
  by_cases carry : rounded n = 2^53
  · rw [if_pos carry]
    by_cases ov : e + 2 ≥ 2047
    · rw [if_pos ov, if_pos (by omega : e * 2^52 + rounded n ≥ 2047 * 2^52)]
    · rw [if_neg ov, if_neg (by omega : ¬e * 2^52 + rounded n ≥ 2047 * 2^52), if_pos carry]
      apply congrArg (fun x => (x, ({inexact := n % 8 != 0} : Exceptions)))
      unfold encode
      apply congrArg (BitVec.ofNat 64)
      omega
  · rw [if_neg carry]
    by_cases ov : e + 1 ≥ 2047
    · rw [if_pos ov, if_pos (by omega : e * 2^52 + rounded n ≥ 2047 * 2^52)]
    · rw [if_neg ov, if_neg (by omega : ¬e * 2^52 + rounded n ≥ 2047 * 2^52), if_neg carry]
      apply congrArg (fun x => (x, ({inexact := n % 8 != 0} : Exceptions)))
      unfold encode
      apply congrArg (BitVec.ofNat 64)
      omega

theorem left {n e u : Nat} (rep : Represents n e u) (pos : 0 < e) :
    Represents (n * 2) (e - 1) u := by
  unfold Represents
  rw [Nat.mul_assoc, ← Nat.pow_succ', show (e-1).succ = e by omega]
  exact rep

theorem right (neg : Bool) {n e u : Nat} (rep : Represents n e u) (big : 2^56 ≤ n) :
    ∃ v, Represents (stickyRight n 1) (e+1) v ∧ roundUnits neg u = roundUnits neg v := by
  unfold Represents at *
  by_cases h : e < 3
  · have even : n % 2 = 0 := by
      have choices : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases choices with rfl | rfl | rfl <;> omega
    refine ⟨u, ?_,rfl⟩
    simp only [stickyRight, show 2^1 = 2 by decide, even, if_true]
    rw [Nat.pow_succ', ← Nat.mul_assoc, show n/2*2 = n by omega, rep]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [Nat.add_comm 3 s, Nat.pow_add, ← Nat.mul_assoc] at rep
  have eq : n * 2^s = u := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 8) rep
  refine ⟨stickyRight n 1 * 2^(s+1), ?_, eq ▸ rounded_carry neg n s big⟩
  rw [show 3+s+1 = s+1+3 by omega, Nat.pow_add, ← Nat.mul_assoc]

end Libp2p.ScoreMeshLeave.RISCV64.Sum
