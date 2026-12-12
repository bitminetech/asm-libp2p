import Reference.QConnBind

namespace Libp2p.QConnOf

def argumentBytes : Nat := 8
def resultBytes : Nat := 8
def phaseField : Nat := 4
def flagsField : Nat := 8
def quicBit : Nat := 10

/-- The count and geometry belong to the validated State. Map entries and all
candidate row values are data, including stale and out-of-range values. -/
structure Lookup where
  extent : Nat
  geometry : Conn.Geometry
  map : Nat
  layout : QConnBind.Layout extent geometry map
  handle : BitVec 64
  entry : Nat → BitVec 32
  phase : Nat → BitVec 32
  flags : Nat → BitVec 64
  boundHandle : Nat → BitVec 64

def Lookup.key (q : Lookup) : Nat := QConnBind.handleSlot q.handle

def Lookup.index (q : Lookup) : Nat := (q.entry q.key).toNat

def Lookup.offset (q : Lookup) : Nat := q.geometry.start + q.index * Conn.stride

def Lookup.inMap (q : Lookup) : Prop := q.key < q.geometry.count
instance (q : Lookup) : Decidable q.inMap := inferInstanceAs (Decidable (q.key < q.geometry.count))

def Lookup.inRows (q : Lookup) : Prop := q.index < q.geometry.count
instance (q : Lookup) : Decidable q.inRows := inferInstanceAs (Decidable (q.index < q.geometry.count))

def Lookup.active (q : Lookup) : Prop := q.phase q.index ≠ 0
instance (q : Lookup) : Decidable q.active := inferInstanceAs (Decidable (q.phase q.index ≠ 0))

def Lookup.quic (q : Lookup) : Prop := (q.flags q.index).getLsbD quicBit = true
instance (q : Lookup) : Decidable q.quic :=
  inferInstanceAs (Decidable ((q.flags q.index).getLsbD quicBit = true))

def Lookup.matches (q : Lookup) : Prop := q.boundHandle q.index = q.handle
instance (q : Lookup) : Decidable q.matches :=
  inferInstanceAs (Decidable (q.boundHandle q.index = q.handle))

/-- Zero denotes no matching row. Every successful lookup returns a positive
State-relative offset, including a lookup using a handle whose low word is zero. -/
def Lookup.result (q : Lookup) : Nat :=
  if q.inMap ∧ q.inRows ∧ q.active ∧ q.quic ∧ q.matches then q.offset else 0

theorem Lookup.row_fits (q : Lookup) (within : q.inRows) : q.offset + Conn.stride ≤ q.extent := by
  have table := q.layout.connections.inState
  have index : q.index < q.geometry.count := within
  unfold offset Conn.stride at *
  omega

theorem Lookup.offset_aligned (q : Lookup) : q.offset % 8 = 0 := by
  unfold offset Conn.stride
  rw [Nat.add_mod, q.layout.connections.aligned, Nat.mul_mod]
  simp

theorem Lookup.result_range (q : Lookup) : q.result = 0 ∨ 0 < q.result ∧ q.result + Conn.stride ≤ q.extent := by
  unfold result
  split
  · rename_i matchRow
    have head := q.layout.connections.startAfterHeader
    exact Or.inr ⟨by unfold offset; omega, q.row_fits matchRow.2.1⟩
  · exact Or.inl rfl

theorem Lookup.compareKey (q : Lookup) :
    (BitVec.ofNat 64 q.key).toNat < (BitVec.ofNat 64 q.geometry.count).toNat ↔ q.inMap := by
  have keyFits : q.key < 2^32 := Nat.mod_lt _ (by decide)
  have countFits := Nat.lt_of_le_of_lt q.layout.connections.countLimit (by decide : 65536 < 2^64)
  simp only [BitVec.toNat_ofNat, Lookup.inMap,
    Nat.mod_eq_of_lt (Nat.lt_trans keyFits (by decide : 2^32 < 2^64)), Nat.mod_eq_of_lt countFits]

theorem Lookup.compareIndex (q : Lookup) :
    ((q.entry q.key).setWidth 64).toNat < (BitVec.ofNat 64 q.geometry.count).toNat ↔ q.inRows := by
  have countFits := Nat.lt_of_le_of_lt q.layout.connections.countLimit (by decide : 65536 < 2^64)
  have indexFits := Nat.lt_trans (q.entry q.key).isLt (by decide : 2^32 < 2^64)
  simp only [Lookup.inRows, Lookup.index, BitVec.toNat_setWidth, Nat.mod_eq_of_lt indexFits,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits]

theorem Lookup.keyWord (q : Lookup) :
    (q.handle.setWidth 32).setWidth 64 = BitVec.ofNat 64 q.key := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rfl

theorem Lookup.offsetWord (q : Lookup) :
    BitVec.ofNat 64 q.geometry.start + (q.entry q.key).setWidth 64 * 1680#64 =
      BitVec.ofNat 64 q.offset := by
  unfold Lookup.offset Lookup.index Conn.stride
  rw [BitVec.ofNat_add, BitVec.ofNat_mul]
  have wide : (q.entry q.key).setWidth 64 = BitVec.ofNat 64 (q.entry q.key).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [wide]

def Lookup.mapOffset (q : Lookup) : Nat := q.map + 4 * q.key

theorem Lookup.map_fits (q : Lookup) (bounded : q.inMap) : q.mapOffset + 4 ≤ q.extent := by
  have key : q.key < q.geometry.count := bounded
  have fit := q.layout.mapFits
  unfold mapOffset QConnBind.mapStride at *
  omega

theorem Lookup.map_aligned (q : Lookup) : q.mapOffset % 4 = 0 := by
  have aligned := q.layout.mapAligned
  change q.map % 8 = 0 at aligned
  have low : q.map % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd q.map (by decide : 4 ∣ 8), aligned]
  unfold mapOffset
  rw [Nat.add_mod, low]
  simp

theorem Lookup.shiftedMapAddress (q : Lookup) (state : BitVec 64) :
    state + BitVec.ofNat 64 q.map + (BitVec.ofNat 64 q.key <<< (2 : Nat)) =
      state + BitVec.ofNat 64 q.mapOffset := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, mapOffset, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.add_assoc, BitVec.mul_comm (BitVec.ofNat 64 q.key)]
  rfl

theorem phase_eq_zero (phase : BitVec 32) : phase.setWidth 64 = 0 ↔ phase = 0 := by
  constructor
  · intro wide
    have narrow := congrArg (BitVec.setWidth 32) wide
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq] at narrow
    exact narrow
  · rintro rfl
    rfl

theorem quic_mask (flags : BitVec 64) : flags &&& 1024#64 ≠ 0 ↔ flags.getLsbD quicBit = true := by
  have fact : flags &&& 1024#64 = if flags.getLsbD quicBit then 1024#64 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i fit
    have single : (1024#64).getLsbD i = (i == quicBit) := by
      change Nat.testBit (2^quicBit) i = (i == quicBit)
      rw [Nat.testBit_two_pow]
      by_cases h : quicBit = i
      · subst i
        simp
      · simp [h, Ne.symm h]
    by_cases bit : i = quicBit
    · subst i
      cases val : flags.getLsbD quicBit <;> simp [BitVec.getLsbD_and, single, val]
    · cases val : flags.getLsbD quicBit <;> simp [BitVec.getLsbD_and, single, bit]
  rw [fact]
  cases (flags.getLsbD quicBit) <;> decide

/-- Numbered rejection gates and the matched outcome, in read order. -/
def Lookup.stage (q : Lookup) : Nat :=
  if ¬ q.inMap then 0 else if ¬ q.inRows then 1 else if ¬ q.active then 2
  else if ¬ q.quic then 3 else if ¬ q.matches then 4 else 5

/-- First five entries are the last inspected instruction before miss. The
sixth is the final match test. A miss performs its zeroing instruction. -/
def Lookup.path (q : Lookup) (cuts : List Nat) (miss : Nat) (tail : List Nat) : List Nat :=
  List.range (cuts[q.stage]! + 1) ++ (if q.stage = 5 then [] else [miss]) ++ tail

end Libp2p.QConnOf
