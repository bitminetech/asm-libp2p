import Reference.QStreamBind

namespace Libp2p.QStreamOf

open QStreamBind (Geometry Layout handleSlot mapOffset mapStride mapField stateStartField
  stateCountField maxStreams stride)

def liveField : Nat := 4

def idField : Nat := 16

/-- The input handle and contents of the selected map entry and record.
    Values for unread entries remain arbitrary. -/
structure Lookup where
  extent : Nat
  geometry : Geometry
  map : Nat
  handle : BitVec 64
  index : BitVec 32
  live : BitVec 32
  id : BitVec 64
  layout : Layout extent geometry map

namespace Lookup

def key (q : Lookup) : Nat := handleSlot q.handle

def slot (q : Lookup) : Nat := StreamAt.slotOffset q.geometry.start q.index.toNat

def mapWord (q : Lookup) : Nat := mapOffset q.map q.handle

def result (q : Lookup) : Nat :=
  if q.key < q.geometry.count then
    if q.index.toNat < q.geometry.count then
      if q.live ≠ 0 then
        if q.id = q.handle then q.slot else 0
      else 0
    else 0
  else 0

theorem count_fits (q : Lookup) : q.geometry.count < 2^64 :=
  Nat.lt_of_le_of_lt q.layout.streams.countLimit (by decide)

theorem key_fits (q : Lookup) : q.key < 2^32 :=
  Nat.mod_lt _ (by decide)

theorem keyWord (q : Lookup) :
    (q.handle.setWidth 32).setWidth 64 = BitVec.ofNat 64 q.key := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, key, handleSlot]

theorem countWord (q : Lookup) : (BitVec.ofNat 64 q.geometry.count).toNat = q.geometry.count := by
  simp [Nat.mod_eq_of_lt q.count_fits]

theorem keyBound (q : Lookup) :
    (BitVec.ofNat 64 q.key).toNat < (BitVec.ofNat 64 q.geometry.count).toNat ↔
      q.key < q.geometry.count := by
  rw [q.countWord, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans q.key_fits (by decide : 2^32 < 2^64))]

theorem indexBound (q : Lookup) :
    (q.index.setWidth 64).toNat < (BitVec.ofNat 64 q.geometry.count).toNat ↔
      q.index.toNat < q.geometry.count := by
  rw [q.countWord, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans q.index.isLt (by decide : 2^32 < 2^64))]

theorem map_fits (q : Lookup) (bound : q.key < q.geometry.count) :
    q.mapWord + 4 ≤ q.extent ∧ q.mapWord % 4 = 0 := QStreamBind.map_fits q.layout bound

theorem record_fits (q : Lookup) (bound : q.index.toNat < q.geometry.count) :
    StreamAt.stateHeaderSize ≤ q.slot ∧ q.slot + 24 ≤ q.extent ∧ q.slot % 8 = 0 := by
  have valid : StreamAt.Layout q.extent q.geometry.start q.geometry.count :=
    ⟨q.layout.streams.aligned, q.layout.streams.startAfterHeader, q.layout.streams.countLimit,
      q.layout.streams.inState⟩
  have fits := StreamAt.recordFits valid bound
  have header := q.layout.streams.startAfterHeader
  refine ⟨?_, ?_, StreamAt.aligned valid q.index.toNat⟩
  · unfold slot StreamAt.slotOffset
    omega
  · change q.slot + 368 ≤ q.extent at fits
    omega

set_option linter.unusedSimpArgs false in
theorem result_eq_offset (q : Lookup) :
    q.result ≠ 0 ↔
      q.key < q.geometry.count ∧ q.index.toNat < q.geometry.count ∧ q.live ≠ 0 ∧ q.id = q.handle := by
  by_cases hk : q.key < q.geometry.count
  · by_cases hi : q.index.toNat < q.geometry.count
    · have nonzero : q.slot ≠ 0 := by
        have lower : 2008 ≤ q.slot := (q.record_fits hi).1
        omega
      by_cases hl : q.live = 0
      · simp [result, hk, hi, hl]
      · by_cases hh : q.id = q.handle <;> simp [result, hk, hi, hl, hh, nonzero]
    · simp [result, hk, hi]
  · simp [result, hk]


theorem mapAddress (q : Lookup) (state : BitVec 64) :
    state + BitVec.ofNat 64 q.map + (BitVec.ofNat 64 q.key <<< (2 : Nat)) =
      state + BitVec.ofNat 64 q.mapWord := by
  unfold mapWord mapOffset mapStride key
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
  rfl

theorem slotWord (q : Lookup) :
    q.index.setWidth 64 * 368#64 + BitVec.ofNat 64 q.geometry.start = BitVec.ofNat 64 q.slot := by
  unfold slot StreamAt.slotOffset StreamAt.streamStride
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]
  congr
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

end Lookup
end Libp2p.QStreamOf
