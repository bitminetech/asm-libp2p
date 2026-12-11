import Reference.PeerAt

namespace Libp2p.ListScore

/-- The four-byte list entries index the independently bounded peer table. -/
def listCapacity : Nat := 65536
def scoreOffset : Nat := 160

/-- Read the score's exact 64-bit representation without floating-point arithmetic. -/
def lookup (list : List UInt32) (table : List (BitVec 64)) (index : Nat) : Option (BitVec 64) := do
  let peer ← list[index]?
  table[peer.toNat]?

structure Layout (listCount listBytes total tableStart peerCount index peer : Nat) : Prop where
  listCountBound : listCount ≤ listCapacity
  listFits : 4 * listCount ≤ listBytes
  table : PeerAt.Layout total tableStart peerCount
  indexValid : index < listCount
  peerValid : peer < peerCount

theorem list_entry_fits {n extent total start count i p : Nat}
    (layout : Layout n extent total start count i p) : 4 * i + 4 ≤ extent := by
  have index := layout.indexValid
  have fits := layout.listFits
  omega

theorem score_fit {n extent total start count i p : Nat}
    (layout : Layout n extent total start count i p) :
    PeerAt.slotOffset start p + scoreOffset + 8 ≤ total := by
  have fits := PeerAt.recordFits layout.table layout.peerValid
  unfold scoreOffset
  unfold PeerAt.peerStride at fits
  omega

end Libp2p.ListScore
