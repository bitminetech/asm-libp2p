import Requirements.SeenExpire
import Proofs.SeenDropTailReference

namespace Libp2p.SeenExpire

def slot (head used capacity : Word) : Word :=
  let delta := head - used
  delta + (SeenTail.signMask delta &&& capacity)

theorem slot_eq {c : Config} {r : Row} {rs : List Row}
    (v : SeenDropTail.Valid (dropRequest c r rs)) :
    slot (word c.head) (word (rs.length+1)) (word c.capacity) = word r.del.target.index := by
  have upper := v.upper
  have lower := v.lower
  have used := v.used
  simp only [dropRequest, SeenArgs.maxCapacity] at upper lower used
  have target := v.target (by simp [dropRequest])
  simp only [dropRequest, SeenDropTail.oldest, SeenTail.wrap_once lower] at target
  rw [target,slot,SeenTail.signMask_eq]
  have signed : 2^63 ≤ (word c.head - word (rs.length+1)).toNat ↔ c.head < rs.length+1 := by
    simp only [word,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  apply BitVec.eq_of_toNat_eq
  by_cases h : c.head < rs.length+1
  · rw [if_pos (signed.mpr h),BitVec.allOnes_and,if_pos (show c.head + c.capacity - (rs.length+1) < c.capacity by omega)]
    simp only [word,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  · rw [if_neg (mt signed.mp h),show (0 : Word) &&& word c.capacity = 0#64 from BitVec.zero_and,BitVec.add_zero,if_neg (show ¬c.head + c.capacity - (rs.length+1) < c.capacity by omega)]
    simp only [word,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega

theorem timestamp_fits {c : Config} {r : Row} {rs : List Row}
    (v : SeenDropTail.Valid (dropRequest c r rs)) :
    r.del.target.index * SeenTail.entryBytes + 48 ≤ 96*c.capacity := by
  have target := v.target (by simp [dropRequest])
  have lower := v.lower
  simp only [dropRequest, SeenDropTail.oldest] at target lower
  rw [target]
  have := Nat.mod_lt (c.head+c.capacity-(rs.length+1)) (show 0 < c.capacity by omega)
  unfold SeenTail.entryBytes SeenArgs.entryBytes
  omega

end Libp2p.SeenExpire
