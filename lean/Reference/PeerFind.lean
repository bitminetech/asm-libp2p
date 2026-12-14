import Reference.ByteComparison

namespace Libp2p.PeerFind

def stride : Nat := 184
def fixedStateExtent : Nat := 2008
def maxPeerSlots : Nat := 65535
def idExtent : Nat := 48

structure PeerID where
  bytes : ByteArray
  sizeFits : bytes.size = idExtent
  length : Nat
  lengthFits : length ≤ idExtent

structure Entry where
  occupancy : BitVec 32
  id : PeerID

/-- The reference compares only the declared prefix of each record. Padding may differ. -/
def equalID (left right : PeerID) : Bool :=
  if h : left.length = right.length then
    decide (EthLib.Base.readBytes left.bytes 0 left.length
      (by simpa [left.sizeFits] using left.lengthFits) =
      EthLib.Base.readBytes right.bytes 0 left.length
        (by simpa [right.sizeFits, h] using right.lengthFits))
  else false

def qualifies (id : PeerID) (entry : Entry) : Bool :=
  entry.occupancy != 0#32 && equalID entry.id id

def eligible (id : PeerID) (table : Nat) (entries : List Entry) : List (Nat × Entry) :=
  (entries.zipIdx.map fun (entry, i) => (table + i * stride, entry)).filter
    (fun (_, entry) => qualifies id entry)

/-- The first matching offset is nonzero in initialized state. Zero denotes absence. -/
def reference (id : PeerID) (table : Nat) (entries : List Entry) : Nat :=
  ((eligible id table entries).head?.map Prod.fst).getD 0

structure Geometry (state extent table count : Nat) : Prop where
  alignedState : state % 8 = 0
  alignedTable : table % 8 = 0
  headerFits : fixedStateExtent ≤ table
  countFits : count ≤ maxPeerSlots
  tableFits : table + count * stride ≤ extent
  endFits : state + extent < 2^64

theorem record_bounds {state extent table count i : Nat}
    (g : Geometry state extent table count) (hi : i < count) :
    0 < table + i * stride ∧ (table + i * stride) % 8 = 0 ∧
    table + i * stride + 72 ≤ extent ∧ state + (table + i * stride + 72) < 2^64 := by
  have hTable := g.headerFits
  have hAligned := g.alignedTable
  have hFit := g.tableFits
  have hEnd := g.endFits
  simp only [fixedStateExtent] at hTable
  simp only [stride] at hFit ⊢
  omega

theorem comparator (left right : PeerID) :
    ByteComparison.evaluate
      { leftExtent := idExtent, rightExtent := idExtent, leftOffset := 0, rightOffset := 0
        count := left.length, rightLength := right.length }
      left.bytes right.bytes left.sizeFits right.sizeFits = some (equalID left right) := by
  simp [ByteComparison.evaluate, ByteComparison.Job.Valid, equalID, left.lengthFits, right.lengthFits]
  split <;> rfl

end Libp2p.PeerFind
