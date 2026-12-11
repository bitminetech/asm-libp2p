namespace Libp2p.TopicAt

/-- Pinned State offsets and Topic stride from the repository layout. -/
def topicOffsetField : Nat := 1344
def stateHeaderSize : Nat := 2008
def topicStride : Nat := 456
def maxTopics : Nat := 4096

/-- The caller owns a well-formed State and supplies an index in its topic table. -/
structure Layout (total start count : Nat) : Prop where
  offsetAligned : start % 8 = 0
  offsetAfterHeader : stateHeaderSize ≤ start
  countBound : count ≤ maxTopics
  tableFits : start + count * topicStride ≤ total

def slotOffset (start index : Nat) : Nat := start + index * topicStride

theorem recordFits {total start count index : Nat} (layout : Layout total start count)
    (indexValid : index < count) : slotOffset start index + topicStride ≤ total := by
  have fits := layout.tableFits
  unfold slotOffset topicStride at fits ⊢
  omega

theorem aligned {total start count : Nat} (layout : Layout total start count) (index : Nat) :
    slotOffset start index % 8 = 0 := by
  have h := layout.offsetAligned
  unfold slotOffset topicStride
  omega

theorem scalarOffset (start index : BitVec 64) :
    start + index * BitVec.ofNat 64 topicStride = BitVec.ofNat 64 (slotOffset start.toNat index.toNat) := by
  unfold slotOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

end Libp2p.TopicAt
