import Proofs.BehaviourPenaltyRISCV64RoundLeaf

namespace Libp2p.BehaviourPenalty.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem shift_loss (w : Word) (d : Nat) (fits : d ≤ 64) :
    (w <<< (64-d)).toNat = (w.toNat % 2^d) * 2^(64-d) := by
  have power : 2^64 = 2^d * 2^(64-d) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le fits]
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, power, Nat.mul_mod_mul_right]

private theorem sticky_large (w : Word) (d : Nat) (large : 64 ≤ d) :
    (nonzeroBit w).toNat = stickyRight w.toNat d := by
  have bounded := Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) large)
  unfold stickyRight
  dsimp only
  rw [Nat.div_eq_of_lt bounded, Nat.mod_eq_of_lt bounded, nonzeroBit_spec]
  split <;> rfl

theorem align_uses_sticky (w : Word) (d : Nat) :
    let aligned :=
      if d ≥ 64 then nonzeroBit w
      else (w >>> d) ||| nonzeroBit (w <<< (64-d))
    aligned.toNat = stickyRight w.toNat d := by
  dsimp only
  split
  · rename_i large
    exact sticky_large w d large
  · rename_i small
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nonzeroBit_spec, shift_loss w d (by omega)]
    have exactness : w.toNat % 2^d * 2^(64-d) = 0 ↔ w.toNat % 2^d = 0 := by
      simp [Nat.mul_eq_zero]
    unfold stickyRight
    dsimp only
    by_cases zero : w.toNat % 2^d = 0
    · simp only [zero, if_true, Nat.zero_mul]
      change w.toNat / 2^d ||| 0 = _
      rw [Nat.or_zero]
    · rw [if_neg zero, if_neg (fun h => zero (exactness.mp h))]
      rfl

end Libp2p.BehaviourPenalty.RISCV64
