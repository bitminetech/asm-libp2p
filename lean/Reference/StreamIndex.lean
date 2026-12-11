import Reference.StreamAt

namespace Libp2p.StreamIndex

export Libp2p.StreamAt (Layout maxStreams slotOffset streamStride streamOffsetField stateHeaderSize)

def slotIndex (start offset : Nat) : Nat := (offset - start) / streamStride

/-- The offset names the first byte of an existing stream record. -/
def RecordOffset (start count offset : Nat) : Prop :=
  ∃ index < count, offset = slotOffset start index

theorem slotIndex_slotOffset (start index : Nat) :
    slotIndex start (slotOffset start index) = index := by
  simp [slotIndex, Libp2p.StreamAt.slotOffset, Nat.mul_div_cancel _ (by decide : 0 < streamStride)]

theorem indexBound {total start count offset : Nat} (layout : Layout total start count)
    (valid : RecordOffset start count offset) : slotIndex start offset < maxStreams := by
  obtain ⟨index, inside, rfl⟩ := valid
  rw [slotIndex_slotOffset]
  exact Nat.lt_of_lt_of_le inside layout.countBound

end Libp2p.StreamIndex
