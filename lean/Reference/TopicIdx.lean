import Reference.TopicAt

namespace Libp2p.TopicIdx

export Libp2p.TopicAt (Layout maxTopics slotOffset topicStride topicOffsetField stateHeaderSize)

def slotIndex (start offset : Nat) : Nat := (offset - start) / topicStride

/-- The offset names the first byte of an existing topic record. -/
def RecordOffset (start count offset : Nat) : Prop :=
  ∃ index < count, offset = slotOffset start index

theorem slotIndex_slotOffset (start index : Nat) :
    slotIndex start (slotOffset start index) = index := by
  simp [slotIndex, Libp2p.TopicAt.slotOffset, Nat.mul_div_cancel _ (by decide : 0 < topicStride)]

theorem indexBound {total start count offset : Nat} (layout : Layout total start count)
    (valid : RecordOffset start count offset) : slotIndex start offset < maxTopics := by
  obtain ⟨index, inside, rfl⟩ := valid
  rw [slotIndex_slotOffset]
  exact Nat.lt_of_lt_of_le inside layout.countBound

end Libp2p.TopicIdx
