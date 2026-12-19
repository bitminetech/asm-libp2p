import Proofs.ScoreMeshLeaveRISCV64Normalize
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


theorem carry {ew w : Word} {e u : Nat} (neg : Bool)
    (ex : ew.toNat = e + 1) (bound : e ≤ 2045) (rep : Represents w.toNat e u)
    (low : 2^55 ≤ w.toNat ∨ e = 0) (hi : w.toNat < 2^57) :
    Flow 85 137 25 (at85 ew w (bit neg)) (answer (roundUnits neg u)) := by
  by_cases h : w.toNat < 2^56
  · exact (shortSum _ _ _ (beq_iff_eq.mpr ((shiftedZero w 56).mpr h))).seq
      (packFlow neg _ _ ex (by omega) rep low h)
  have path := wideSum ew w (bit neg) (beq_eq_false_iff_ne.mpr (mt (shiftedZero w 56).mp h))
  obtain ⟨v,rep',want⟩ := right neg rep (by omega)
  let t := (w >>> (1 : Nat)) ||| (w &&& 1)
  have head : t.toNat = stickyRight w.toNat 1 ∧ 2^55 ≤ t.toNat ∧ t.toNat < 2^56 := by
    unfold t stickyRight
    rw [BitVec.toNat_or,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change w.toNat / 2 ||| (w.toNat &&& 1) = _ ∧ 2^55 ≤ w.toNat / 2 ||| (w.toNat &&& 1) ∧ w.toNat / 2 ||| (w.toNat &&& 1) < 2^56
    rw [Nat.and_one_is_mod]
    by_cases even : w.toNat % 2 = 0
    · rw [even,Nat.or_zero]
      simp only [show 2^1 = 2 by decide,if_true,true_and]
      omega
    · have odd : w.toNat % 2 = 1 := by omega
      simp only [show 2^1 = 2 by decide,odd, Nat.one_ne_zero, if_false,sticky_bit,true_and]
      omega
  have inc : (ew + 1#64).toNat = e+1+1 := by
    rw [BitVec.toNat_add,ex]
    change (e+1+1)%2^64 = _
    omega
  rw [← head.1] at rep'
  rw [want]
  exact path.seq (packFlow neg _ _ inc (by omega) rep' (.inl head.2.1) head.2.2)

theorem arithmetic {x y ew a b : Word} (ord : key y ≤ key x) (fin : exponent x ≠ 2047)
    (ex : ew.toNat = effective x) (aa : a.toNat = significand x * 8) (bb : b.toNat = aligned x y) :
    Flow 83 137 355 (at83 ew a b (bit (sign x)) (bit (sign x != sign y)) 0)
      (answer (Binary64.rvAdd x y)) := by
  have bound : effective x - 1 ≤ 2045 := by
    have bx : exponent x < 2048 := Nat.mod_lt _ (by decide)
    unfold effective; split <;> omega
  have ex' : ew.toNat = (effective x - 1)+1 := by have := eff_pos x; omega
  have lt := sig_bound x
  have le := (aligned_order ord).1
  obtain ⟨u,rep,matchSum⟩ := finite ord fin
  rw [matchSum]
  by_cases same : sign x = sign y
  · have sum : (a + b).toNat = amount x y := by
      rw [BitVec.toNat_add, aa,bb,Nat.mod_eq_of_lt (by omega)]
      simp [amount,magnitude,same]
    have minSum : 2^55 ≤ (a + b).toNat ∨ effective x - 1 = 0 := by
      rw [BitVec.toNat_add,aa,bb,Nat.mod_eq_of_lt (by omega)]
      by_cases k : 1 < effective x
      · have := wide x k; omega
      · omega
    have room : (a + b).toNat < 2^57 := by rw [BitVec.toNat_add]; omega
    rw [← sum] at rep
    have first := plus ew a b (bit (sign x)) 0 0 (by decide)
    simp only [same,bne_self_eq_false, beq_self_eq_true, Bool.true_or,Bool.and_true, show bit false = 0 by rfl] at first ⊢
    exact (first.seq (carry _ ex' bound rep minSum room)).weaken (by decide)
  · have diff : (a-b).toNat = amount x y := by
      rw [BitVec.toNat_sub_of_le (by change b.toNat ≤ a.toNat;omega),aa,bb]
      simp [amount,magnitude,same]
    have sub := minus ew a b (bit (sign x)) 1 0 (by decide)
    rw [← diff] at rep ⊢
    simp only [bne_iff_ne.mpr same, beq_eq_false_iff_ne.mpr same, Bool.false_or,show bit true = 1 by rfl]
    by_cases z : a-b = 0
    · have u0 : u = 0 := by unfold Represents at rep;rw [z] at rep;change 0 * 2^_ = u * 8 at rep;rw [Nat.zero_mul] at rep;omega
      rw [u0]
      have zero : ((a-b).toNat != 0) = false := by rw [z];rfl
      rw [zero, Bool.and_false]
      exact (sub.seq (cancel _ _ _ _ (beq_iff_eq.mpr z))).weaken (by decide)
    · have nz : (a-b).toNat ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq h)
      rw [bne_iff_ne.mpr nz, Bool.and_true]
      have small : (a-b).toNat < 2^56 := by
        rw [BitVec.toNat_sub_of_le (by change b.toNat ≤ a.toNat;omega)]
        omega
      exact (sub.seq (different _ _ _ _ (beq_eq_false_iff_ne.mpr z))).seq
        (normalize _ 55 _ _ ex' (by omega) rep nz (by omega) small)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
