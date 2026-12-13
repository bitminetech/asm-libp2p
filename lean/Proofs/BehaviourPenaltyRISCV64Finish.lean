import Proofs.BehaviourPenaltyRISCV64Jam
import Proofs.BehaviourPenaltyUnits

namespace Libp2p.BehaviourPenalty.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem guardLog (padded : Nat) (low : 2^55 ≤ padded) (high : padded < 2^56) :
    padded.log2 = 55 := by
  have live : padded ≠ 0 := by omega
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.log2_lt live).2 high)) ((Nat.le_log2 live).2 low)

/-- Once the padded significand has its leading bit at bit 55, the last leaf
    computes the encoding using three rounding bits and biased exponent carry. -/
theorem normalized_guard_result (negative : Bool) (padded scale : Nat)
    (low : 2^55 ≤ padded) (high : padded < 2^56)
    (finite : (roundUnits negative (padded * 2^scale)).2.overflow = false) :
    (roundUnits negative (padded * 2^scale) =
      (BitVec.ofNat 64 ((if negative then 2^63 else 0) +
        (scale + 3)*2^52 + (padded + 3 + (padded/8)%2)/8), {inexact := padded % 8 != 0})) ∧
    (scale + 3)*2^52 + (padded + 3 + (padded/8)%2)/8 < 2^63 := by
  have log : (padded * 2^scale).log2 = 55 + scale := by
    rw [log2_scale (by omega : padded ≠ 0), guardLog padded low high]
  have large : ¬ padded * 2^scale < 2^52 := by
    have pos := Nat.two_pow_pos scale
    have ge := Nat.mul_le_mul_left padded (show 1 ≤ 2^scale by omega)
    rw [Nat.mul_one] at ge
    omega
  have quantum : (padded * 2^scale).log2 - 52 = 3 + scale := by omega
  unfold roundUnits at finite ⊢
  rw [if_neg large, quantum] at finite ⊢
  dsimp only at finite ⊢
  rw [nearest_scale] at finite ⊢
  have rounded := round_even_shift (n := padded) (k := 3) (by decide)
  change (nearest padded 3).1 = (padded + 3 + (padded / 8) % 2) / 8 at rounded
  have lower : 2^52 ≤ (nearest padded 3).1 := by rw [rounded]; omega
  have upper : (nearest padded 3).1 ≤ 2^53 := by rw [rounded]; omega
  generalize calcEq : nearest padded 3 = output at finite rounded lower upper ⊢
  obtain ⟨sig, ix⟩ := output
  dsimp only at finite rounded lower upper ⊢
  have inexact : ix = (padded % 8 != 0) := (congrArg Prod.snd calcEq).symm
  have fit : ¬ (3 + scale + if sig = 2^53 then 2 else 1) ≥ 2047 := by
    intro bad
    rw [if_pos bad] at finite
    contradiction
  refine ⟨?_, ?_⟩
  · rw [if_neg fit, inexact, ← rounded]
    apply congrArg (fun bits => (bits, ({inexact := padded % 8 != 0} : Exceptions)))
    unfold encode
    apply congrArg (BitVec.ofNat 64)
    by_cases carry : sig = 2^53
    · simp only [if_pos carry]
      omega
    · simp only [if_neg carry]
      omega
  · rw [← rounded]
    by_cases carry : sig = 2^53
    · simp only [if_pos carry] at fit
      omega
    · simp only [if_neg carry] at fit
      omega

/-- A left normalization step for a nonzero difference is exact, so the
    subtraction normalization loop changes only the scale of the integer. -/
theorem normalize_value (padded shift scale : Nat) (fits : shift ≤ scale) :
    padded * 2^shift * 2^(scale-shift) = padded * 2^scale := by
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le fits]

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.normalized_guard_result
