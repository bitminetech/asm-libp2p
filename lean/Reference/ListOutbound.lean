import Reference.PeerAt

namespace Libp2p.ListOutbound

/-- The four-byte list entries index the independently bounded peer table. -/
def listCapacity : Nat := 65536
def flagsOffset : Nat := 72
def outboundMask : BitVec 64 := 1

def outbound (flags : BitVec 64) : Bool := flags.getLsbD 0

def lookup (list : List UInt32) (table : List (BitVec 64)) (index : Nat) : Option Bool := do
  let peer ← list[index]?
  let flags ← table[peer.toNat]?
  return outbound flags

def outcome (flag : Bool) : BitVec 64 := if flag then 1 else 0

theorem mask_outcome (flags : BitVec 64) : flags &&& outboundMask = outcome (outbound flags) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  change (flags.getLsbD i && (1#64).getLsbD i) = (outcome (outbound flags)).getLsbD i
  rw [BitVec.getLsbD_one]
  cases i with
  | zero =>
    unfold outbound outcome
    cases flags.getLsbD 0 <;> decide
  | succ i =>
    unfold outcome
    split <;> simp [BitVec.getLsbD_one]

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

theorem flags_fit {n extent total start count i p : Nat}
    (layout : Layout n extent total start count i p) :
    PeerAt.slotOffset start p + flagsOffset + 8 ≤ total := by
  have fits := PeerAt.recordFits layout.table layout.peerValid
  unfold flagsOffset
  unfold PeerAt.peerStride at fits
  omega

end Libp2p.ListOutbound
