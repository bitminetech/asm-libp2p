namespace Libp2p.StreamAt

/-- Pinned State offsets and Topic stride from the repository layout. -/
def streamOffsetField : Nat := 1312
def stateHeaderSize : Nat := 2008
def streamStride : Nat := 368
def maxStreams : Nat := 1048576

/-- The caller owns a well-formed State and supplies an index in its stream table. -/
structure Layout (total start count : Nat) : Prop where
  offsetAligned : start % 8 = 0
  offsetAfterHeader : stateHeaderSize ≤ start
  countBound : count ≤ maxStreams
  tableFits : start + count * streamStride ≤ total

def slotOffset (start index : Nat) : Nat := start + index * streamStride

theorem recordFits {total start count index : Nat} (layout : Layout total start count)
    (indexValid : index < count) : slotOffset start index + streamStride ≤ total := by
  have fits := layout.tableFits
  unfold slotOffset streamStride at fits ⊢
  omega

theorem aligned {total start count : Nat} (layout : Layout total start count) (index : Nat) :
    slotOffset start index % 8 = 0 := by
  have h := layout.offsetAligned
  unfold slotOffset streamStride
  omega

theorem scalarOffset (start index : BitVec 64) :
    start + index * BitVec.ofNat 64 streamStride = BitVec.ofNat 64 (slotOffset start.toNat index.toNat) := by
  unfold slotOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

end Libp2p.StreamAt
