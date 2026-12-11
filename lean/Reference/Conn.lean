import Reference.Slot

namespace Libp2p.Conn

/-- Initialized connection geometry from the pinned State and Connection requirements. -/
def stateStartField : Nat := 1296
def stateCountField : Nat := 1304
def stride : Nat := 1680

structure Geometry where
  start : Nat
  count : Nat

structure Valid (extent : Nat) (g : Geometry) : Prop where
  startAfterHeader : 2008 ≤ g.start
  aligned : g.start % 8 = 0
  positiveCount : 0 < g.count
  countLimit : g.count ≤ 65536
  inState : g.start + g.count * stride ≤ extent
  extentFits : extent < 2^64

/-- A handle carries its slot index in the low word and its generation in
    the high word. The header stores the generation followed by the live flag.
    An absent slot is represented by offset zero. -/
def lookup (g : Geometry) (readHeader : Nat → BitVec 64) (handle : BitVec 64) : Nat :=
  let index := handle.toNat % 2^32
  if index < g.count then
    let offset := g.start + index * stride
    let header := (readHeader offset).toNat
    if header % 2^32 = handle.toNat / 2^32 ∧ header / 2^32 ≠ 0
    then offset else 0
  else 0

def slotTable (g : Geometry) : Slot.Table := ⟨.connection, g.start, g.count⟩

theorem valid_slot {extent : Nat} {g : Geometry} (h : Valid extent g) :
    Slot.ValidTable extent (slotTable g) :=
  ⟨h.startAfterHeader, h.aligned, h.inState, h.extentFits⟩

theorem lookup_eq_slot (g : Geometry) (readHeader : Nat → BitVec 64) (handle : BitVec 64) :
    lookup g readHeader handle = Slot.lookup (slotTable g) readHeader handle := rfl

end Libp2p.Conn
