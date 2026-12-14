namespace Libp2p.IpCount

def stride : Nat := 184
def fixedStateExtent : Nat := 2008
def maxPeerSlots : Nat := 65535

/-- The two 64-bit words preserve all 16 address bytes, including leading zeros. -/
structure Key where
  lo : BitVec 64
  hi : BitVec 64
  family : BitVec 64
  deriving DecidableEq

structure Entry where
  phase : BitVec 32
  peer : Key
  deriving DecidableEq

def qualifies (key : Key) (entry : Entry) : Bool :=
  decide (entry.phase = 1#32 ∧ entry.peer.lo = key.lo ∧ entry.peer.hi = key.hi ∧
    entry.peer.family = key.family)

/-- Gossipsub P6 counts connected slots sharing the complete address and family. -/
def reference (peer : Key) (entries : List Entry) : Nat :=
  (entries.filter (qualifies peer)).length

@[simp] theorem reference_nil (peer : Key) : reference peer [] = 0 := rfl

theorem reference_cons (peer : Key) (entry : Entry) (tail : List Entry) :
    reference peer (entry :: tail) = reference peer tail + (if qualifies peer entry then 1 else 0) := by
  unfold reference
  cases h : qualifies peer entry <;> simp [h]

theorem reference_le_length (peer : Key) (entries : List Entry) :
    reference peer entries ≤ entries.length := by
  induction entries with
  | nil => simp
  | cons entry tail ih =>
    rw [reference_cons]
    split <;> simp only [List.length_cons] <;> omega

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
    table + i * stride + 120 ≤ extent ∧ state + (table + i * stride + 120) < 2^64 := by
  have hTable := g.headerFits
  have hAligned := g.alignedTable
  have hFit := g.tableFits
  have hEnd := g.endFits
  simp only [fixedStateExtent] at hTable
  simp only [stride] at hFit ⊢
  omega

theorem boundary_vectors :
    let k : Key := ⟨5, 0, 4⟩
    reference k [] = 0 ∧
    reference k [⟨1, k⟩, ⟨1, k⟩] = 2 ∧
    reference k [⟨2, k⟩, ⟨0x80000001, k⟩, ⟨1, ⟨5, 1, 4⟩⟩, ⟨1, ⟨5, 0, 6⟩⟩, ⟨1, ⟨0x100000005, 0, 4⟩⟩] = 0 := by
  decide

end Libp2p.IpCount
