import Proofs.ScoreMeshLeaveRISCV64Round
import Proofs.BehaviourPenaltyRISCV64AlignmentMath
import Proofs.BehaviourPenaltyRISCV64Fields
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


theorem scaled (neg sub : Bool) (a b hi lo : Nat) (le : lo ≤ hi) (live : 0 < lo)
    (wide : 1 < hi → 2^52 ≤ a) (small : b < 2^53) :
    let n := magnitude sub (a*8) (stickyRight (b*8) (hi-lo))
    ∃ u, Represents n (hi-1) u ∧
      roundUnits neg (magnitude sub (a*2^(hi-1)) (b*2^(lo-1))) = roundUnits neg u := by
  dsimp only
  by_cases h : 4 ≤ hi
  · refine ⟨_,?_,align_reference neg sub hi lo a b le live h (wide (by omega)) small⟩
    unfold Represents
    rw [show hi-1 = hi-4+3 by omega, Nat.pow_add, ← Nat.mul_assoc]
  refine ⟨_,?_,rfl⟩
  have pairs : (hi = 1 ∧ lo = 1) ∨ (hi = 2 ∧ lo = 1) ∨ (hi = 2 ∧ lo = 2) ∨
    (hi = 3 ∧ lo = 1) ∨ (hi = 3 ∧ lo = 2) ∨ (hi = 3 ∧ lo = 3) := by omega
  rcases pairs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases sub <;> simp [Represents, magnitude, stickyRight] <;> (try split) <;> omega

end Libp2p.ScoreMeshLeave.RISCV64.Sum
