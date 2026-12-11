import Reference.PeerAt

namespace Libp2p.SeenArgs

def entriesField : Nat := 1368
def capacityField : Nat := 1376
def indexField : Nat := 1384
abbrev headerBytes := PeerAt.stateHeaderSize
def maxCapacity : Nat := 16777216
def entryBytes : Nat := 96
def indexCellBytes : Nat := 4

structure Layout (extent entries count index : Nat) : Prop where
  entriesAfterHeader : headerBytes ≤ entries
  entriesAligned : entries % 8 = 0
  nonempty : 0 < count
  countBound : count ≤ maxCapacity
  indexStart : index = entries + count * entryBytes
  indexFits : index + (2 * count) * indexCellBytes ≤ extent
  extentFits : extent < 2^64

structure Description where
  indexOffset : Nat
  slots : Nat
  entriesOffset : Nat
  stride : Nat

/-- The index follows the fixed-size entries and has twice their configured capacity. -/
def describe (entries capacity index : Nat) : Description :=
  ⟨index, 2 * capacity, entries, entryBytes⟩

theorem fieldsFit {extent entries count index : Nat} (layout : Layout extent entries count index) :
    entriesField + 8 ≤ extent ∧ capacityField + 8 ≤ extent ∧ indexField + 8 ≤ extent := by
  obtain ⟨header, _, _, _, start, fits, _⟩ := layout
  unfold headerBytes PeerAt.stateHeaderSize at header
  unfold entriesField capacityField indexField entryBytes indexCellBytes at *
  omega

theorem tablesFit {extent entries count index : Nat} (layout : Layout extent entries count index) :
    index % 8 = 0 ∧ entries + count * entryBytes ≤ extent ∧ 2 * count < 2^64 := by
  obtain ⟨_, aligned, _, bound, start, fits, _⟩ := layout
  unfold maxCapacity entryBytes indexCellBytes at *
  omega

theorem shift_slots (count : BitVec 64) :
    count <<< (1 : Nat) = BitVec.ofNat 64 (2 * count.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

end Libp2p.SeenArgs
