import Reference.StreamIndex

namespace Libp2p.StreamIndex

theorem reciprocal_value (offset start : BitVec 64) (index : Nat)
    (valid : offset.toNat = slotOffset start.toNat index) (bound : index < 2^32) :
    (((offset - start) * 0x1d37a6f4e#64).extractLsb' 5 32).setWidth 64 =
      BitVec.ofNat 64 (slotIndex start.toNat offset.toNat) := by
  have offsetWord : offset = start + BitVec.ofNat 64 (index * 368) := by
    have same : BitVec.ofNat 64 offset.toNat = offset := by simp
    rw [← same, valid]
    simp [Libp2p.StreamAt.slotOffset, Libp2p.StreamAt.streamStride, BitVec.ofNat_add]
  have congruence : BitVec.ofNat 37 (368 * 0x1d37a6f4e) = 32#37 := by decide +kernel
  have low :
      (BitVec.ofNat 64 (index * 368) * 0x1d37a6f4e#64).setWidth 37 =
        BitVec.ofNat 37 (32 * index) := by
    rw [← BitVec.ofNat_mul, BitVec.setWidth_ofNat_of_le (by decide : 37 ≤ 64),
      Nat.mul_assoc, BitVec.ofNat_mul, congruence, Nat.mul_comm 32, BitVec.ofNat_mul]
  have indexValue : slotIndex start.toNat offset.toNat = index := by
    rw [valid, slotIndex_slotOffset]
  rw [indexValue, offsetWord, BitVec.add_comm, BitVec.add_sub_cancel]
  have take (word : BitVec 64) : word.extractLsb' 5 32 =
      (word.setWidth 37).extractLsb' 5 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit within
    have inLow : 5 + bit < 37 := by omega
    simp [within, inLow]
  rw [take, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 32 * index < 2^37 by omega), Nat.shiftRight_eq_div_pow]
  simp only [show (2^5 : Nat) = 32 by decide, Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  rw [Nat.mod_eq_of_lt bound, BitVec.toNat_ofNat]

theorem machineIndex (offset start : BitVec 64) {total count : Nat}
    (layout : Layout total start.toNat count) (valid : RecordOffset start.toNat count offset.toNat) :
    (((offset - start) * 0x1d37a6f4e#64).extractLsb' 5 32).setWidth 64 =
      BitVec.ofNat 64 (slotIndex start.toNat offset.toNat) := by
  obtain ⟨index, inside, h⟩ := valid
  have maximum := layout.countBound
  exact reciprocal_value offset start index h (by unfold Libp2p.StreamAt.maxStreams at maximum; omega)

end Libp2p.StreamIndex
