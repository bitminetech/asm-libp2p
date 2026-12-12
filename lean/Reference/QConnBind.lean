import Reference.Conn

namespace Libp2p.QConnBind

def handleField : Nat := 0
def slotField : Nat := 8
def bindingBytes : Nat := 16
def mapField : Nat := 1496
def handleInSlot : Nat := 1664
def mapStride : Nat := 4
def wordAlignment : Nat := 8

/-- The borrowed State has an initialized connection table and QUIC connection map. -/
structure Layout (extent : Nat) (g : Conn.Geometry) (map : Nat) : Prop where
  connections : Conn.Valid extent g
  mapAfterConnections : g.start + g.count * Conn.stride ≤ map
  mapAligned : map % wordAlignment = 0
  mapFits : map + g.count * mapStride ≤ extent

def handleSlot (handle : BitVec 64) : Nat := handle.toNat % 2^32

def handleOffset (g : Conn.Geometry) (index : Nat) : Nat :=
  g.start + index * Conn.stride + handleInSlot

def mapOffset (map : Nat) (handle : BitVec 64) : Nat :=
  map + handleSlot handle * mapStride

def mapUpdate (g : Conn.Geometry) (map index : Nat) (handle : BitVec 64) :
    Option (Nat × BitVec 32) :=
  if handleSlot handle < g.count then some (mapOffset map handle, BitVec.ofNat 32 index)
  else none

theorem handle_fits {extent : Nat} {g : Conn.Geometry} {map index : Nat}
    (layout : Layout extent g map) (indexValid : index < g.count) :
    handleOffset g index + 8 ≤ map ∧ handleOffset g index % wordAlignment = 0 := by
  have fit := layout.mapAfterConnections
  have align := layout.connections.aligned
  unfold handleOffset handleInSlot wordAlignment Conn.stride at *
  constructor
  · omega
  · rw [Nat.add_mod, Nat.add_mod g.start, align]
    have row := Nat.mul_mod index 1680 8
    simp at row
    simp [row]

theorem map_fits {extent : Nat} {g : Conn.Geometry} {map : Nat} {handle : BitVec 64}
    (layout : Layout extent g map) (inRange : handleSlot handle < g.count) :
    mapOffset map handle + 4 ≤ extent ∧ mapOffset map handle % 4 = 0 := by
  have fit := layout.mapFits
  have align := layout.mapAligned
  unfold wordAlignment at align
  have mapAligned : map % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd map (by decide : 4 ∣ 8), align]
  unfold mapOffset mapStride at *
  constructor
  · omega
  · rw [Nat.add_mod, mapAligned]
    simp

def quotientWord (bytes : BitVec 64) : BitVec 32 :=
  (bytes >>> (4 : Nat)).setWidth 32 * 0xd8fd8fd9#32

theorem quotientWord_index (index : Nat) (fits : index ≤ 65536) :
    quotientWord (BitVec.ofNat 64 (index * Conn.stride)) = BitVec.ofNat 32 index := by
  have small : index * Conn.stride < 2^64 := by
    unfold Conn.stride
    omega
  have shift : (BitVec.ofNat 64 (index * Conn.stride) >>> (4 : Nat)).toNat = index * 105 := by
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    change (index * 1680) / 16 = index * 105
    rw [Nat.mul_div_assoc index (by decide : 16 ∣ 1680)]
  have narrow : (BitVec.ofNat 64 (index * Conn.stride) >>> (4 : Nat)).setWidth 32 =
      BitVec.ofNat 32 index * 105#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, shift]
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    have mod : index % 2^32 = index := Nat.mod_eq_of_lt (by omega)
    rw [mod]
  rw [quotientWord, narrow, BitVec.mul_assoc]
  change BitVec.ofNat 32 index * (105#32 * 0xd8fd8fd9#32) = _
  rw [show 105#32 * 0xd8fd8fd9#32 = 1#32 by decide +kernel, BitVec.mul_one]

/-- Portable arguments and initialized layout supplied by the actual caller. -/
structure Binding where
  extent : Nat
  geometry : Conn.Geometry
  map : Nat
  index : Nat
  handle : BitVec 64
  layout : Layout extent geometry map
  inTable : index < geometry.count

namespace Binding

def slot (b : Binding) : Nat := b.geometry.start + b.index * Conn.stride
def key (b : Binding) : Nat := handleSlot b.handle
def writesMap (b : Binding) : Bool := b.key < b.geometry.count

theorem extent_fits (b : Binding) : b.extent < 2^64 := b.layout.connections.extentFits

theorem slot_fits (b : Binding) : b.slot + Conn.stride ≤ b.extent := by
  have fit := b.layout.connections.inState
  have bound := b.inTable
  unfold slot Conn.stride at *
  omega

theorem slotDelta (b : Binding) :
    BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start =
      BitVec.ofNat 64 (b.index * Conn.stride) := by
  rw [slot, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem slotIndexWord (b : Binding) :
    quotientWord (BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start) =
      BitVec.ofNat 32 b.index := by
  rw [b.slotDelta]
  exact quotientWord_index b.index (Nat.le_trans (Nat.le_of_lt b.inTable) b.layout.connections.countLimit)

theorem key_fits (b : Binding) : b.key < 2^32 :=
  Nat.mod_lt _ (by decide)

theorem count_fits (b : Binding) : b.geometry.count < 2^64 :=
  Nat.lt_of_le_of_lt b.layout.connections.countLimit (by decide)

theorem compareKey (b : Binding) :
    (BitVec.ofNat 64 b.key).toNat < (BitVec.ofNat 64 b.geometry.count).toNat ↔
      b.key < b.geometry.count := by
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans b.key_fits (by decide : 2^32 < 2^64)),
    Nat.mod_eq_of_lt b.count_fits]

theorem keyWord (b : Binding) :
    (b.handle.setWidth 32).setWidth 64 = BitVec.ofNat 64 b.key := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

theorem handleAddress (b : Binding) (state : BitVec 64) :
    state + BitVec.ofNat 64 b.slot + 1664#64 =
      state + BitVec.ofNat 64 (handleOffset b.geometry b.index) := by
  rw [handleOffset, handleInSlot, BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

theorem mapAddress (b : Binding) (state : BitVec 64) :
    state + BitVec.ofNat 64 b.map + BitVec.ofNat 64 b.key * 4#64 =
      state + BitVec.ofNat 64 (mapOffset b.map b.handle) := by
  rw [mapOffset, mapStride, BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
  rfl

end Binding

end Libp2p.QConnBind
