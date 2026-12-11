namespace Libp2p.PeerOther

def stride : Nat := 1680
def fixedStateExtent : Nat := 2008
def maxConnectionSlots : Nat := 65536

structure Entry where
  phase : BitVec 32
  peer : BitVec 64
  deriving DecidableEq

def qualifies (peer : BitVec 64) (excluded offset : Nat) (entry : Entry) : Bool :=
  decide (offset ≠ excluded ∧ entry.phase = 6#32 ∧ entry.peer = peer)

def eligible (peer : BitVec 64) (excluded table : Nat) (entries : List Entry) :
    List (Nat × Entry) :=
  (entries.zipIdx.map fun (record, i) => (table + i * stride, record)).filter
    (fun (offset, record) => qualifies peer excluded offset record)

/-- State-relative offset of the first qualifying record in table order. -/
def reference (peer : BitVec 64) (excluded table : Nat) (entries : List Entry) : Nat :=
  ((eligible peer excluded table entries).head?.map Prod.fst).getD 0

/-- Preconditions concern an independently established readable byte extent. -/
structure Geometry (state extent table count : Nat) : Prop where
  alignedState : state % 8 = 0
  alignedTable : table % 8 = 0
  headerFits : fixedStateExtent ≤ table
  countFits : count ≤ maxConnectionSlots
  tableFits : table + count * stride ≤ extent
  endFits : state + extent < 2^64

theorem record_bounds {state extent table count i : Nat}
    (g : Geometry state extent table count) (hi : i < count) :
    0 < table + i * stride ∧ (table + i * stride) % 8 = 0 ∧
    table + i * stride + 24 ≤ extent ∧ state + (table + i * stride + 24) < 2^64 := by
  have hTable := g.headerFits
  have hAligned := g.alignedTable
  have hFit := g.tableFits
  have hEnd := g.endFits
  simp only [fixedStateExtent] at hTable
  simp only [stride] at hFit ⊢
  omega

theorem boundary_vectors :
    reference 5 2008 2008 [] = 0 ∧
    reference 5 2008 2008 [⟨6, 5⟩] = 0 ∧
    reference 5 3688 2008 [⟨6, 5⟩, ⟨6, 5⟩] = 2008 ∧
    reference 5 2008 2008 [⟨6, 5⟩, ⟨5, 5⟩, ⟨6, 7⟩, ⟨6, 5⟩] = 7048 ∧
    reference 5 2008 2008 [⟨6, 5⟩, ⟨0x80000006, 5⟩, ⟨6, 0x100000005⟩] = 0 := by
  decide

end Libp2p.PeerOther
