import Proofs.ScoreMeshLeaveRISCV64Shift
import Proofs.ScoreMeshLeaveRISCV64HiddenSteps
import Proofs.ScoreMeshLeaveRISCV64SplitSteps
import Proofs.ScoreMeshLeaveRISCV64Arithmetic
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


def fields (x y : Word) := at59 x (counterExponent x) (counterExponent y) (frac x) (frac y)
  (bit (sign x)) (bit (sign x != sign y)) 2047 0

theorem key_exp (x : Word) : (x <<< (1 : Nat)) >>> (53 : Nat) = counterExponent x := by
  apply BitVec.eq_of_toNat_eq
  simp only [counterExponent, counterMagnitude,BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem low52 (x : Word) : (x <<< (12 : Nat)) >>> (12 : Nat) = frac x := by
  apply BitVec.eq_of_toNat_eq
  unfold frac
  rw [fraction_word,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  unfold fraction
  omega

theorem xorSign (x y : Word) : sign (x ^^^ y) = (sign x != sign y) := by
  unfold sign
  rw [BitVec.getLsbD_xor]

theorem splitFields (x y : Word) : Flow 47 59 12 (at47 x y 0) (fields x y) := by
  have h := unpack x y 0
  rw [key_exp, key_exp, low52,low52,sign_word,sign_word,xorSign] at h
  exact h

theorem hiddenBits (x y s t : Word) :
    Flow 62 70 6 (at62 (counterExponent x) (counterExponent y) (frac x) (frac y) s t hidden 0)
      (at70 (expField x) (expField y) (sigField x) (sigField y) s t 0) := by
  have a : Flow 62 66 3 (at62 (counterExponent x) (counterExponent y) (frac x) (frac y) s t hidden 0)
      (at66 (expField x) (counterExponent y) (sigField x) (frac y) s t hidden 0) := by
    unfold expField sigField
    by_cases z : counterExponent x = 0
    · rw [if_pos z,if_pos z]
      exact tinyHi _ _ _ _ _ _ _ _ (beq_iff_eq.mpr z)
    · rw [if_neg z,if_neg z]
      exact normalHi _ _ _ _ _ _ _ _ (beq_eq_false_iff_ne.mpr z)
  refine a.seq (m := 3) ?_
  unfold expField sigField
  by_cases z : counterExponent y = 0
  · rw [if_pos z,if_pos z]
    exact tinyLo _ _ _ _ _ _ _ _ (beq_iff_eq.mpr z)
  · rw [if_neg z,if_neg z]
    exact normalLo _ _ _ _ _ _ _ _ (beq_eq_false_iff_ne.mpr z)

theorem finitePath {x y : Word} (ord : key y ≤ key x) (fin : exponent x ≠ 2047) :
    Flow 59 137 376 (fields x y) (answer (Binary64.rvAdd x y)) := by
  have notSpecial : counterExponent x ≠ 2047#64 := by
    rw [Ne, ← BitVec.toNat_inj,exponent_word]
    exact fin
  have a := ordinary x (counterExponent x) (counterExponent y) (frac x) (frac y)
    (bit (sign x)) (bit (sign x != sign y)) 2047 0 (beq_eq_false_iff_ne.mpr notSpecial)
  have b := a.seq (hiddenBits x y _ _)
  have hx : (expField x).toNat = effective x := effective_word x
  have hy : (expField y).toNat = effective y := effective_word y
  have levelOrder : (expField y).toNat ≤ (expField x).toNat := by rw [hx,hy]; exact (order ord).2.1
  have c := b.seq (shift _ _ _ _ _ _ levelOrder)
  have jamSpec : (jam (sigField y <<< (3 : Nat)) ((expField x).toNat - (expField y).toNat)).toNat =
      aligned x y := by
    rw [show ∀ w k, (jam w k).toNat = stickyRight w.toNat k from align_uses_sticky,
      padding, hx, hy]
    rfl
  exact c.seq (arithmetic ord fin hx (padding x) jamSpec)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
