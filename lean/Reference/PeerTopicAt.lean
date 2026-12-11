namespace Libp2p.PeerTopicAt

/-- State header offsets and table geometry pinned to the repository requirements. -/
def topicCountField : Nat := 1352
def peerTopicOffsetField : Nat := 1360
def stateHeaderSize : Nat := 2008
def recordSize : Nat := 64
def maxPeers : Nat := 65535
def maxTopics : Nat := 4096

structure Layout (total start peers topics : Nat) : Prop where
  offsetAligned : start % 8 = 0
  offsetAfterHeader : stateHeaderSize ≤ start
  peersBound : peers ≤ maxPeers
  topicsBound : topics ≤ maxTopics
  tableFits : start + (peers * topics) * recordSize ≤ total

def slotOffset (start topics peer topic : Nat) : Nat :=
  start + (peer * topics + topic) * recordSize

theorem indexFits {peers topics peer topic : Nat}
    (peerValid : peer < peers) (topicValid : topic < topics) :
    peer * topics + topic < peers * topics := by
  have next := Nat.mul_le_mul_right topics (Nat.succ_le_of_lt peerValid)
  rw [Nat.succ_mul] at next
  omega

theorem recordFits {total start peers topics peer topic : Nat}
    (layout : Layout total start peers topics)
    (peerValid : peer < peers) (topicValid : topic < topics) :
    slotOffset start topics peer topic + recordSize ≤ total := by
  have fits := layout.tableFits
  have index := indexFits peerValid topicValid
  unfold slotOffset recordSize at fits ⊢
  omega

theorem aligned {total start peers topics : Nat} (layout : Layout total start peers topics)
    (peer topic : Nat) : slotOffset start topics peer topic % 8 = 0 := by
  have h := layout.offsetAligned
  unfold slotOffset recordSize
  omega

/-- Each intermediate natural value and the resulting offset fit a machine word. -/
theorem noWrap {total start peers topics peer topic : Nat}
    (layout : Layout total start peers topics)
    (peerValid : peer < peers) (topicValid : topic < topics) (extent : total ≤ 2^64) :
    peer * topics < 2^64 ∧ peer * topics + topic < 2^64 ∧
    (peer * topics + topic) * recordSize < 2^64 ∧
    slotOffset start topics peer topic < 2^64 := by
  have fits := recordFits layout peerValid topicValid
  unfold slotOffset recordSize at fits ⊢
  omega

theorem scalarOffset (start topics peer topic : BitVec 64) :
    start + (peer * topics + topic) * BitVec.ofNat 64 recordSize =
      BitVec.ofNat 64 (slotOffset start.toNat topics.toNat peer.toNat topic.toNat) := by
  unfold slotOffset
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Libp2p.PeerTopicAt
