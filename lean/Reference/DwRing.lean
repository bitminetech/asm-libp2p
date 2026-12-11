namespace Libp2p.DwRing

/-- State and Config field offsets and the fixed IDONTWANT entry layout. -/
def ringSlotsField : Nat := 1176
def ringOffsetField : Nat := 1480
def stateHeaderSize : Nat := 2008
def recordSize : Nat := 48
def maxPeers : Nat := 65535
def maxSlots : Nat := 4096

structure Layout (extent start peers slots : Nat) : Prop where
  offsetAligned : start % 8 = 0
  offsetAfterHeader : stateHeaderSize ≤ start
  peersBound : peers ≤ maxPeers
  slotsBound : slots ≤ maxSlots
  tableFits : start + (peers * slots) * recordSize ≤ extent

def ringOffset (start slots peer : Nat) : Nat :=
  start + (peer * slots) * recordSize

theorem ringFits {extent start peers slots peer : Nat}
    (layout : Layout extent start peers slots) (peerValid : peer < peers) :
    ringOffset start slots peer + slots * recordSize ≤ extent := by
  have next := Nat.mul_le_mul_right slots (Nat.succ_le_of_lt peerValid)
  rw [Nat.succ_mul] at next
  have bound := Nat.mul_le_mul_right recordSize next
  have fits := layout.tableFits
  rw [Nat.add_mul] at bound
  unfold ringOffset
  omega

theorem zeroSlots (start peer : Nat) : ringOffset start 0 peer = start := by
  simp [ringOffset]

theorem aligned {extent start peers slots : Nat} (layout : Layout extent start peers slots)
    (peer : Nat) : ringOffset start slots peer % 8 = 0 := by
  have h := layout.offsetAligned
  unfold ringOffset recordSize
  omega

/-- Products, the scaled offset and the entire selected ring fit the State region.
    The zero-slot ring has zero extent and uses the allocated start boundary. -/
theorem noWrap {extent start peers slots peer : Nat}
    (layout : Layout extent start peers slots) (peerValid : peer < peers) (fits : extent < 2^64) :
    peer * slots < 2^64 ∧ (peer * slots) * 3 < 2^64 ∧
    (peer * slots) * recordSize < 2^64 ∧ ringOffset start slots peer < 2^64 := by
  have ring := ringFits layout peerValid
  unfold ringOffset recordSize at ring ⊢
  omega

theorem absoluteNoWrap {extent start peers slots peer base : Nat}
    (layout : Layout extent start peers slots) (peerValid : peer < peers)
    (baseFits : base + extent < 2^64) :
    base + ringOffset start slots peer < 2^64 := by
  have ring := ringFits layout peerValid
  omega

theorem maximumRingTableBytes {extent start peers slots : Nat}
    (layout : Layout extent start peers slots) : (peers * slots) * recordSize < 2^34 := by
  have a := Nat.mul_le_mul layout.peersBound layout.slotsBound
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right recordSize a) (by decide)

theorem scalarOffset (start slots peer : BitVec 64) :
    start + (peer * slots) * BitVec.ofNat 64 recordSize =
      BitVec.ofNat 64 (ringOffset start.toNat slots.toNat peer.toNat) := by
  unfold ringOffset
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Libp2p.DwRing
