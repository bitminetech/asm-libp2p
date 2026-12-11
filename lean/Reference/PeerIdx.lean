import Reference.PeerAt

namespace Libp2p.PeerIdx

export Libp2p.PeerAt (Layout maxPeers slotOffset peerStride peerOffsetField stateHeaderSize)

def slotIndex (start offset : Nat) : Nat := (offset - start) / peerStride

/-- The offset names the first byte of an existing peer record. -/
def RecordOffset (start count offset : Nat) : Prop :=
  ∃ index < count, offset = slotOffset start index

theorem slotIndex_slotOffset (start index : Nat) :
    slotIndex start (slotOffset start index) = index := by
  simp [slotIndex, Libp2p.PeerAt.slotOffset, Nat.mul_div_cancel _ (by decide : 0 < peerStride)]

theorem indexBound {total start count offset : Nat} (layout : Layout total start count)
    (valid : RecordOffset start count offset) : slotIndex start offset < maxPeers := by
  obtain ⟨index, inside, rfl⟩ := valid
  rw [slotIndex_slotOffset]
  exact Nat.lt_of_lt_of_le inside layout.countBound

end Libp2p.PeerIdx
