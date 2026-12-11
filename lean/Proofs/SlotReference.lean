import Reference.Slot

namespace Libp2p.Slot

theorem table_fields (kind : TableKind) :
    kind.nodeField % 8 = 0 ∧ kind.nodeField + 16 ≤ 2008 ∧ kind.stride % 8 = 0 ∧ 8 ≤ kind.stride := by
  cases kind <;> decide +kernel

theorem record_range (table : Table) {extent index : Nat}
    (valid : ValidTable extent table) (inside : index < table.count) :
    0 < recordOffset table index ∧ recordOffset table index % 8 = 0 ∧
    recordOffset table index + 8 ≤ extent ∧ recordOffset table index < 2^64 := by
  have fields := table_fields table.kind
  have outer := Nat.mul_le_mul_right table.kind.stride (Nat.succ_le_of_lt inside)
  rw [Nat.succ_mul] at outer
  have bound := valid.fits
  have full := valid.representable
  have fixed := valid.fixed
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold recordOffset
    omega
  · simp [recordOffset, Nat.add_mod, Nat.mul_mod, valid.aligned, fields.2.2.1]
  · unfold recordOffset
    have stride := fields.2.2.2
    omega
  · unfold recordOffset
    omega

theorem recordOffset_word (table : Table) {extent index : Nat}
    (valid : ValidTable extent table) (inside : index < table.count) :
    BitVec.ofNat 64 table.start + BitVec.ofNat 64 index * BitVec.ofNat 64 table.kind.stride =
      BitVec.ofNat 64 (recordOffset table index) ∧
    (BitVec.ofNat 64 (recordOffset table index)).toNat = recordOffset table index := by
  constructor
  · simp [recordOffset, BitVec.ofNat_add, BitVec.ofNat_mul]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (record_range table valid inside).2.2.2]

theorem absent (table : Table) (readHeader : Nat → BitVec 64) (handle : BitVec 64)
    (outside : table.count ≤ Handle.index handle) :
    lookup table readHeader handle = 0 := by
  rw [lookup, if_neg (Nat.not_lt.mpr outside)]

theorem known_handle (table : Table) (readHeader : Nat → BitVec 64) (handle : BitVec 64)
    (inside : Handle.index handle < table.count) :
    lookup table readHeader handle =
      if Header.generation (readHeader (recordOffset table (Handle.index handle))) =
           Handle.generation handle ∧
         Header.live (readHeader (recordOffset table (Handle.index handle))) ≠ 0
      then recordOffset table (Handle.index handle) else 0 := by
  rw [lookup, if_pos inside]

theorem low32_nat (word : BitVec 64) : (low32 word).toNat = Handle.index word := by
  unfold Handle.index low32
  simp only [BitVec.toNat_setWidth]
  have cut : word.toNat % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  exact Nat.mod_eq_of_lt (by omega)

theorem high32_nat (word : BitVec 64) : (high32 word).toNat = Handle.generation word := by
  simp [high32, Handle.generation, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem count_lt_word {table : Table} {extent : Nat} (valid : ValidTable extent table) :
    table.count < 2^64 := by
  have h := valid.fits
  have validExtent := valid.representable
  cases table with
  | mk kind start count =>
    cases kind <;> simp [TableKind.stride] at h ⊢ <;> omega

theorem lookup_word (table : Table) {extent : Nat} (valid : ValidTable extent table)
    (readHeader : BitVec 64 → BitVec 64) (handle : BitVec 64) :
    (if low32 handle < countWord table then
      if isLive (readHeader (offsetWord table handle)) handle then offsetWord table handle else 0#64
      else 0#64) =
    BitVec.ofNat 64 (lookup table (fun offset => readHeader (BitVec.ofNat 64 offset)) handle) := by
  have below : low32 handle < countWord table ↔ Handle.index handle < table.count := by
    rw [BitVec.lt_def, low32_nat, countWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (count_lt_word valid)]
  by_cases inRange : Handle.index handle < table.count
  · have eq : low32 handle = BitVec.ofNat 64 (Handle.index handle) := by
      rw [← low32_nat]; exact (BitVec.ofNat_toNat 64 (low32 handle)).symm
    have offset : offsetWord table handle = BitVec.ofNat 64 (recordOffset table (Handle.index handle)) := by
      rw [offsetWord, eq, (recordOffset_word table valid inRange).1]
    have liveEq (header : BitVec 64) :
        isLive header handle ↔
          Header.generation header = Handle.generation handle ∧ Header.live header ≠ 0 := by
      change _ ↔ Handle.index header = Handle.generation handle ∧ Handle.generation header ≠ 0
      rw [← low32_nat header, ← high32_nat handle, ← high32_nat header]
      change _ ↔ _ ∧ _ ≠ (0#64).toNat
      constructor <;> intro ⟨generation, live⟩
      · exact ⟨congrArg BitVec.toNat generation, fun h => live (BitVec.eq_of_toNat_eq h)⟩
      · exact ⟨BitVec.eq_of_toNat_eq generation, fun h => live (congrArg BitVec.toNat h)⟩
    rw [if_pos (below.mpr inRange), known_handle _ _ _ inRange, offset]
    let header := readHeader (BitVec.ofNat 64 (recordOffset table (Handle.index handle)))
    by_cases live : isLive header handle
    · rw [if_pos live, if_pos ((liveEq header).mp live)]
    · rw [if_neg live, if_neg (fun h => live ((liveEq header).mpr h))]
  · rw [if_neg (fun h => inRange (below.mp h)), lookup, if_neg inRange]

theorem indexed_offset (table : Table) {extent : Nat} (valid : ValidTable extent table)
    (h : BitVec 64) (inside : low32 h < countWord table) :
    ∃ offset : Nat, offset + 8 ≤ extent ∧ offset % 8 = 0 ∧
      offsetWord table h = BitVec.ofNat 64 offset := by
  have index : Handle.index h < table.count := by
    simpa only [BitVec.lt_def, low32_nat, countWord, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (count_lt_word valid)] using inside
  have low : low32 h = BitVec.ofNat 64 (Handle.index h) := by
    rw [← low32_nat]
    exact (BitVec.ofNat_toNat 64 (low32 h)).symm
  refine ⟨_, (record_range table valid index).2.2.1, (record_range table valid index).2.1, ?_⟩
  rw [offsetWord, low, (recordOffset_word table valid index).1]

end Libp2p.Slot
