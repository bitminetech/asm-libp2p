import Proofs.ScoreMeshLeaveRISCV64PackSteps
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D.Functions

private theorem packWord (mag sgn : Word) (p : Nat) (neg : Bool)
    (unsigned : mag.toNat = p) (signValue : sgn = if neg then 1#64 else 0)
    (payload : p < 2^63) :
    mag ||| (sgn <<< (63 : Nat)) = BitVec.ofNat 64 ((if neg then 2^63 else 0) + p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, unsigned, signValue]
  cases neg
  · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    change p ||| 0 = p % 2^64
    rw [Nat.or_zero, Nat.mod_eq_of_lt (Nat.lt_trans payload (by decide : 2^63 < 2^64))]
  · simp only [if_true]
    change p ||| (1#64 <<< (63 : Nat)).toNat = (2^63 + p) % 2^64
    have high : (1#64 <<< (63 : Nat)).toNat = 2^63 := by decide +kernel
    have fit : 2^63 + p < 2^64 := Nat.add_lt_add_left payload _
    rw [high, Nat.or_comm, Nat.mod_eq_of_lt fit]
    exact (Nat.two_pow_add_eq_or_of_lt payload 1).symm

private theorem guardParts (w : Word) (high : w.toNat < 2^56) :
    (roundGuardWord w).toNat = (w.toNat + 3 + (w.toNat/8)%2)/8 := by
  let n := w.toNat
  let sig := (n + 3 + n / 8 % 2) / 8
  change n < 2^56 at high
  have rNat : (roundGuardWord w).toNat = sig := by
    have odd : ((w >>> (3 : Nat)) &&& 1#64).toNat = n / 8 % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    rw [roundGuardWord, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_add_of_lt, BitVec.toNat_add_of_lt, odd]
    · rfl
    · change n + 3 < 2^64
      omega
    · rw [BitVec.toNat_add_of_lt, odd]
      · change n + 3 + n / 8 % 2 < 2^64
        omega
      · change n + 3 < 2^64
        omega
  exact rNat


theorem minusOne (ew : Word) (e : Nat) (exp : ew.toNat = e+1) :
    (ew + (-1#64)).toNat = e := by
  have h : 1#64 ≤ ew := by change 1 ≤ ew.toNat; omega
  have raw := BitVec.toNat_sub_of_le h
  rw [BitVec.sub_eq_add_neg] at raw
  rw [raw, exp]
  exact Nat.add_sub_cancel _ 1

theorem packFlow (neg : Bool) (ew w : Word) {e u : Nat} (exp : ew.toNat = e+1)
    (bound : e ≤ 2046) (rep : Represents w.toNat e u)
    (lo : 2^55 ≤ w.toNat ∨ e = 0) (hi : w.toNat < 2^56) :
    Flow 103 137 18 (at103 ew w (bit neg)) (answer (roundUnits neg u)) := by
  let mag := ((ew + (-1#64)) <<< (52 : Nat)) + roundGuardWord w
  let limit := 2047#64 <<< (52 : Nat)
  let flags := nonzeroBit (w &&& 7#64)
  have start : Flow 103 115 12 (at103 ew w (bit neg)) (at115 mag flags (bit neg) limit) :=
    roundBits _ _ _
  have payload : mag.toNat = e * 2^52 + rounded w.toNat := by
    dsimp only [mag,rounded]
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, minusOne ew e exp, guardParts w hi]
    omega
  have threshold : limit.toNat = 2047 * 2^52 := by decide +kernel
  rw [pack neg rep lo hi]
  unfold assemble
  dsimp only
  split
  · rename_i over
    have fail : zopz0zI_u mag limit = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have small := (lessWord _ _).mp h
      omega
    have f := (start.seq (overflow _ _ _ _ fail)).seq (packSign _ _ _)
    rw [packWord limit (bit neg) _ neg threshold rfl (by decide)] at f
    exact f
  · rename_i room
    have ok : zopz0zI_u mag limit = true := lessWord _ _ |>.mpr (by omega)
    have f := (start.seq (fits _ _ _ _ ok)).seq (packSign _ _ _)
    have payloadFits : e * 2^52 + rounded w.toNat < 2^63 := by omega
    rw [packWord mag (bit neg) _ neg payload rfl payloadFits] at f
    have ix : flags = bit (w.toNat % 8 != 0) := by
      have mask : (w &&& 7#64).toNat = w.toNat % 8 := by
        rw [BitVec.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 3
      unfold flags bit
      rw [nonzeroBit_spec, mask]
      by_cases z : w.toNat % 8 = 0
      · simp [z]
      · simp [z]
    rw [ix] at f
    simpa only [answer,flagWord,encode,bit,Nat.zero_mul,Nat.add_zero,Bool.false_eq_true,if_false] using f

end Libp2p.ScoreMeshLeave.RISCV64.Sum
