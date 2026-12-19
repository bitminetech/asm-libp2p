import Proofs.ScoreMeshLeaveRISCV64Pack
import Proofs.ScoreMeshLeaveRISCV64SumSteps
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


theorem shiftedZero (w : Word) (k : Nat) : w >>> k = 0 ↔ w.toNat < 2^k := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)

theorem normalize (neg : Bool) (d : Nat) (ew w : Word) {e u : Nat} (ex : ew.toNat = e+1)
    (bound : e ≤ 2046) (rep : Represents w.toNat e u)
    (nz : w.toNat ≠ 0) (room : 55 ≤ w.toNat.log2+d) (hi : w.toNat < 2^56) :
    Flow 95 137 (6*d+21) (at95 ew w (bit neg) 1) (answer (roundUnits neg u)) := by
  induction d using Nat.strongRecOn generalizing ew w e with
  | ind d ih =>
    by_cases eq : ew = 1
    · have low : e = 0 := by rw [eq] at ex; change 1 = e+1 at ex; omega
      exact ((floor _ _ _ _ (beq_iff_eq.mpr eq)).seq
        (packFlow neg _ _ ex bound rep (.inr low) hi)).weaken (by omega)
    have notEnd := beq_eq_false_iff_ne.mpr eq
    by_cases large : 2^55 ≤ w.toNat
    · have top := bne_iff_ne.mpr (mt (shiftedZero w 55).mp (Nat.not_lt.mpr large))
      exact ((leading _ _ _ _ notEnd top).seq
        (packFlow neg _ _ ex bound rep (.inl large) hi)).weaken (by omega)
    have nzE : e ≠ 0 := by
      intro zero
      exact eq (BitVec.eq_of_toNat_eq (by rw [ex,zero];rfl))
    have small := Nat.lt_of_not_ge large
    have step := bump ew w (bit neg) 1 notEnd (by simp [(shiftedZero w 55).mpr small])
    have more : d-1 < d := by have thin := (Nat.log2_lt nz).2 small; omega
    have dec : (ew + (-1#64)).toNat = e-1+1 := by rw [minusOne ew e ex]; omega
    have twice : (w <<< (1 : Nat)).toNat = w.toNat * 2 := by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : w.toNat * 2^1 < 2^64)]
    have recRep : Represents (w <<< (1 : Nat)).toNat (e-1) u := by
      rw [twice]
      exact left rep (by omega)
    have next : 55 ≤ (w <<< (1 : Nat)).toNat.log2 + (d-1) := by
      rw [twice,log2_scale nz 1]
      omega
    exact (step.seq (ih _ more _ _ dec (by omega) recRep
      (by rw [twice];omega) next (by rw [twice];omega))).weaken (by omega)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
