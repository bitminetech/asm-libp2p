import Reference.Slot

namespace Libp2p.Peer

/-- The table descriptor and state values come from the pinned peer layout. -/
def stateStartField : Nat := 1328
def stateCountField : Nat := 1336
def stride : Nat := 184
def stateField : Nat := 4
def connected : BitVec 32 := 1

structure Geometry where
  start : Nat
  count : Nat

structure Valid (extent : Nat) (g : Geometry) : Prop where
  startAfterHeader : 2008 ≤ g.start
  aligned : g.start % 8 = 0
  positiveCount : 0 < g.count
  countLimit : g.count ≤ 65535
  inState : g.start + g.count * stride ≤ extent
  extentFits : extent < 2^64

/-- Look up the peer with the matching generation and exact connected state. -/
def lookup (g : Geometry) (readHeader : Nat → BitVec 64) (handle : BitVec 64) : Nat :=
  let index := Slot.Handle.index handle
  if index < g.count then
    let offset := g.start + index * stride
    let header := readHeader offset
    if Slot.Header.generation header = Slot.Handle.generation handle ∧
        Slot.Header.live header = connected.toNat then offset else 0
  else 0

def slotTable (g : Geometry) : Slot.Table := ⟨.peer, g.start, g.count⟩

theorem valid_slot {extent : Nat} {g : Geometry} (h : Valid extent g) :
    Slot.ValidTable extent (slotTable g) :=
  ⟨h.startAfterHeader, h.aligned, h.inState, h.extentFits⟩

/-- Slot rejects invalid handles before the wrapper observes the connected flag. -/
def validateConnected (readHeader : Nat → BitVec 64) (offset : Nat) : Nat :=
  if offset = 0 then 0
  else if Slot.Header.live (readHeader offset) = connected.toNat then offset else 0

theorem lookup_eq_slot_then_connected {extent : Nat} {g : Geometry} (h : Valid extent g)
    (readHeader : Nat → BitVec 64) (handle : BitVec 64) :
    lookup g readHeader handle =
      validateConnected readHeader (Slot.lookup (slotTable g) readHeader handle) := by
  have nonzero : g.start ≠ 0 := by
    have := h.startAfterHeader
    omega
  unfold lookup Slot.lookup
  simp only [slotTable, Slot.recordOffset, Slot.TableKind.stride, stride] at *
  split
  · by_cases generation : Slot.Header.generation
        (readHeader (g.start + Slot.Handle.index handle * 184)) = Slot.Handle.generation handle
    · by_cases live : Slot.Header.live (readHeader (g.start + Slot.Handle.index handle * 184)) = 0
      · simp [generation, live, validateConnected, connected]
      · simp [generation, live, validateConnected, nonzero]
    · simp [generation, validateConnected]
  · simp [validateConnected]

end Libp2p.Peer
