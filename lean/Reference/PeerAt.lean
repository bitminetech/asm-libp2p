namespace Libp2p.PeerAt

/-- Pinned State offsets and Peer stride from the repository layout. -/
def peerOffsetField : Nat := 1328
def stateHeaderSize : Nat := 2008
def peerStride : Nat := 184
def maxPeers : Nat := 65535

/-- The caller owns a well-formed State and supplies an index in its peer table. -/
structure Layout (total start count : Nat) : Prop where
  offsetAligned : start % 8 = 0
  offsetAfterHeader : stateHeaderSize ≤ start
  countBound : count ≤ maxPeers
  tableFits : start + count * peerStride ≤ total

def slotOffset (start index : Nat) : Nat := start + index * peerStride

theorem recordFits {total start count index : Nat} (layout : Layout total start count)
    (indexValid : index < count) : slotOffset start index + peerStride ≤ total := by
  have fits := layout.tableFits
  unfold slotOffset peerStride at fits ⊢
  omega

theorem aligned {total start count : Nat} (layout : Layout total start count) (index : Nat) :
    slotOffset start index % 8 = 0 := by
  have h := layout.offsetAligned
  unfold slotOffset peerStride
  omega

theorem scalarOffset (start index : BitVec 64) :
    start + index * BitVec.ofNat 64 peerStride = BitVec.ofNat 64 (slotOffset start.toNat index.toNat) := by
  unfold slotOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq]

end Libp2p.PeerAt
