import Reference.CheckEventValidation

namespace Libp2p.CheckEvent

theorem low (v : Word) : (v &&& 7).toNat = v.toNat % 8 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 3

theorem down (v : Word) : (v &&& 0xfffffffffffffff8#64).toNat = v.toNat / 8 * 8 := by
  have eq : v &&& 0xfffffffffffffff8#64 = (v >>> 3) <<< 3 := by
    change v &&& ~~~(7#64) = _
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i bound
    have mask : (7#64).getLsbD i = decide (i < 3) := by
      rw [BitVec.getLsbD_ofNat]
      have m : (7 : Nat) = 2^3 - 1 := rfl
      rw [m, Nat.testBit_two_pow_sub_one]
      simp [bound]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, mask,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 3
    · simp [h, bound]
    · simp [h, bound, show 3 + (i-3) = i by omega]
  rw [eq, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (by have := v.isLt; omega)

theorem deduct (room len : Word) (fits : len.toNat ≤ room.toNat)
    (aligned : room.toNat % 8 = 0) :
    ((room - len) &&& 0xfffffffffffffff8#64).toNat = room.toNat - padded len.toNat := by
  rw [down, BitVec.toNat_sub_of_le fits]
  unfold padded
  omega

end Libp2p.CheckEvent
