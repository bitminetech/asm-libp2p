import Reference.PeerAt

namespace Libp2p.McArgs

def entriesField : Nat := 1392
def capacityField : Nat := 1400
def indexField : Nat := 1408
abbrev headerBytes := PeerAt.stateHeaderSize
def strideField : Nat := 1416
def maxCapacity : Nat := 1048576
def maxPeers : Nat := 65535
def fixedEntryBytes : Nat := 80

/-- The fixed entry fields are followed by two bits per configured peer,
    rounded up to an integral number of 64-bit words. -/
def entryStride (peers : Nat) : Nat := fixedEntryBytes + 8 * ((peers + 31) / 32)
def indexCellBytes : Nat := 4

structure Layout (extent entries count index stride : Nat) : Prop where
  entriesAfterHeader : headerBytes ≤ entries
  entriesAligned : entries % 8 = 0
  nonempty : 0 < count
  countBound : count ≤ maxCapacity
  strideConfigured : ∃ peers, 0 < peers ∧ peers ≤ maxPeers ∧ stride = entryStride peers
  indexStart : index = entries + count * stride
  indexFits : index + (2 * count) * indexCellBytes ≤ extent
  extentFits : extent < 2^64

structure Description where
  indexOffset : Nat
  slots : Nat
  entriesOffset : Nat
  stride : Nat

/-- The index follows the configured-stride entries and has twice their configured capacity. -/
def describe (entries capacity index stride : Nat) : Description :=
  ⟨index, 2 * capacity, entries, stride⟩

theorem fieldsFit {extent entries count index stride : Nat} (layout : Layout extent entries count index stride) :
    entriesField + 8 ≤ extent ∧ capacityField + 8 ≤ extent ∧ indexField + 8 ≤ extent := by
  have head := layout.entriesAfterHeader
  have indexStart := layout.indexStart
  have fits := layout.indexFits
  unfold headerBytes PeerAt.stateHeaderSize at head
  unfold entriesField capacityField indexField indexCellBytes at *
  omega

theorem strideFits {extent entries count index stride : Nat} (layout : Layout extent entries count index stride) :
    strideField + 8 ≤ extent := by
  have head := layout.entriesAfterHeader
  have indexStart := layout.indexStart
  have fits := layout.indexFits
  unfold headerBytes PeerAt.stateHeaderSize at head
  unfold strideField indexCellBytes at *
  omega

theorem strideProperties {extent entries count index stride : Nat}
    (layout : Layout extent entries count index stride) :
    88 ≤ stride ∧ stride ≤ 16464 ∧ stride % 8 = 0 := by
  obtain ⟨peers, nonempty, bound, rfl⟩ := layout.strideConfigured
  unfold entryStride fixedEntryBytes maxPeers at *
  omega

theorem tablesFit {extent entries count index stride : Nat} (layout : Layout extent entries count index stride) :
    index % 8 = 0 ∧ entries + count * stride ≤ extent ∧ 2 * count < 2^64 := by
  have strideAligned := (strideProperties layout).2.2
  have fits := layout.indexFits
  have start := layout.indexStart
  have cap := layout.countBound
  refine ⟨?_, by omega, by unfold maxCapacity at cap; omega⟩
  calc
    index % 8 = (entries % 8 + (count % 8) * (stride % 8)) % 8 := by
      rw [start, Nat.add_mod, Nat.mul_mod count stride]
      simp only [strideAligned, Nat.mul_zero, Nat.zero_mod]
    _ = 0 := by simp only [layout.entriesAligned, strideAligned, Nat.mul_zero, Nat.add_zero, Nat.zero_mod]

theorem shift_slots (count : BitVec 64) :
    count <<< (1 : Nat) = BitVec.ofNat 64 (2 * count.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

end Libp2p.McArgs
