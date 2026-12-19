import Proofs.ScoreMeshLeaveRISCV64Nan
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


theorem switch {x y : Word} (h : ¬key y ≤ key x) :
    Binary64.rvAdd x y = Binary64.rvAdd y x := by
  have separate : (isInfinity x && isInfinity y) = false := by
    rw [BitVec.le_def,key_nat,key_nat] at h
    apply Bool.eq_false_iff.mpr
    intro pair
    simp only [isInfinity, Bool.and_eq_true, beq_iff_eq, exponent,fraction] at pair
    omega
  have flip : (isInfinity y && isInfinity x) = false := by rw [Bool.and_comm];exact separate
  unfold Binary64.rvAdd
  rw [Bool.or_comm (isNaN x), Bool.or_comm (isSignaling x), separate, flip, Int.add_comm]
  simp only [Bool.false_and, Bool.false_eq_true, if_false, Bool.and_assoc, Bool.and_comm (sign x) (sign y)]
  by_cases a : isInfinity x
  · have b : isInfinity y = false := by simpa [a] using separate
    rw [a,b]
    rfl
  · rw [if_neg a,if_neg a]

theorem sortedPath {x y : Word} (ord : key y ≤ key x) :
    Flow 47 137 388 (at47 x y 0) (answer (Binary64.rvAdd x y)) := by
  by_cases ex : exponent x = 2047
  · exact (splitFields x y).seq (specialPath ord ex)
  · exact (splitFields x y).seq (finitePath ord ex)

/-- Both invocations share this block. Its path, answer and flags are independent
    of every incoming scratch register other than the two operand registers. -/
theorem add (x y : Word) :
    Flow 40 137 395 (at40 x y) (answer (Binary64.rvAdd x y)) := by
  by_cases h : key y ≤ key x
  · exact (ordered _ _ ((lessEqualWord _ _).mpr h)).seq (sortedPath h)
  · have rev : key x ≤ key y := by rw [BitVec.le_def] at h ⊢; omega
    rw [switch h]
    exact (swap x y (Bool.eq_false_iff.mpr (fun k => h ((lessEqualWord _ _).mp k)))).seq (sortedPath rev)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
