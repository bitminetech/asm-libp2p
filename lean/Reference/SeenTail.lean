import Reference.SeenArgs

namespace Libp2p.SeenTail

abbrev entriesField := SeenArgs.entriesField
abbrev capacityField := SeenArgs.capacityField
def headField : Nat := 1528
def usedField : Nat := 1536
abbrev entryBytes := SeenArgs.entryBytes

structure Layout (extent entries count index head used : Nat) : Prop where
  table : SeenArgs.Layout extent entries count index
  headBound : head < count
  usedBound : used ≤ count

/-- The oldest occupied row precedes the next insertion position by the used count. -/
def offset (entries count head used : Nat) : Nat :=
  if used = 0 then 0 else entries + ((head + count - used) % count) * entryBytes

theorem wrap_once {count head used : Nat} (headBound : head < count) :
    (head + count - used) % count =
      if head + count - used < count then head + count - used
      else head + count - used - count := by
  let n := head + count - used
  change n % count = if n < count then n else n - count
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · next h =>
    rw [Nat.mod_eq_sub_mod (by omega : count ≤ n), Nat.mod_eq_of_lt]
    dsimp [n]
    omega

theorem fieldsFit {extent entries count index head used : Nat}
    (layout : Layout extent entries count index head used) :
    entriesField + 8 ≤ extent ∧ capacityField + 8 ≤ extent ∧
      headField + 8 ≤ extent ∧ usedField + 8 ≤ extent := by
  have header := layout.table.entriesAfterHeader
  have start := layout.table.indexStart
  have fits := layout.table.indexFits
  unfold SeenArgs.headerBytes PeerAt.stateHeaderSize at header
  unfold entriesField capacityField headField usedField SeenArgs.entriesField SeenArgs.capacityField
  omega

theorem resultFits {extent entries count index head used : Nat}
    (layout : Layout extent entries count index head used) :
    if used = 0 then offset entries count head used = 0 else
      0 < offset entries count head used ∧
        offset entries count head used % 8 = 0 ∧
        offset entries count head used + entryBytes ≤ extent := by
  have nonempty := layout.table.nonempty
  have inside := Nat.mod_lt (head + count - used) nonempty
  have indexStart := layout.table.indexStart
  have fits := layout.table.indexFits
  have header := layout.table.entriesAfterHeader
  have aligned := layout.table.entriesAligned
  unfold SeenArgs.headerBytes PeerAt.stateHeaderSize at header
  unfold offset
  split
  · rfl
  · unfold entryBytes SeenArgs.entryBytes at *
    omega


def signMask (value : BitVec 64) : BitVec 64 := value.sshiftRight 63

theorem signMask_eq (value : BitVec 64) :
    signMask value = if 2^63 ≤ value.toNat then BitVec.allOnes 64 else 0 := by
  have mask : signMask value = if value.msb then BitVec.allOnes 64 else 0 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i within
    have range : ¬ (64 ≤ i) := by omega
    have sign : value.getLsbD 63 = value.msb := (BitVec.msb_eq_getLsbD_last value).symm
    rw [signMask, BitVec.getLsbD_sshiftRight]
    by_cases low : 63 + i < 64
    · have zero : i = 0 := by omega
      subst i
      simp only [if_pos low, Nat.add_zero, sign]
      cases value.msb <;> simp
    · simp only [if_neg low, range, decide_false, Bool.not_false, Bool.true_and]
      cases h : value.msb
      · simp
      · exact (BitVec.getLsbD_allOnes.trans (decide_eq_true within)).symm
  simpa [BitVec.msb_eq_decide] using mask

def scalarOffset (entries count head used : BitVec 64) : BitVec 64 :=
  let delta := head - used
  let row := delta + (signMask delta &&& count)
  (row * BitVec.ofNat 64 entryBytes + entries) &&& signMask (-used)

theorem scalarOffset_eq (entries count head used : BitVec 64)
    (countBound : count.toNat ≤ SeenArgs.maxCapacity)
    (headBound : head.toNat < count.toNat) (usedBound : used.toNat ≤ count.toNat) :
    scalarOffset entries count head used = BitVec.ofNat 64
      (offset entries.toNat count.toNat head.toNat used.toNat) := by
  have usedMask : signMask (-used) =
      if used.toNat = 0 then 0 else BitVec.allOnes 64 := by
    rw [signMask_eq, BitVec.toNat_neg]
    unfold SeenArgs.maxCapacity at countBound
    split <;> split <;> simp_all <;> omega
  unfold scalarOffset offset
  rw [usedMask]
  split
  · simp
  rename_i occupied
  rw [BitVec.and_allOnes, wrap_once headBound]
  have signed : 2^63 ≤ (head - used).toNat ↔ head.toNat < used.toNat := by
    rw [BitVec.toNat_sub]
    unfold SeenArgs.maxCapacity at countBound
    omega
  have row :
      head - used + (signMask (head - used) &&& count) =
        BitVec.ofNat 64
          (if head.toNat + count.toNat - used.toNat < count.toNat then
             head.toNat + count.toNat - used.toNat
           else head.toNat + count.toNat - used.toNat - count.toNat) := by
    rw [signMask_eq]
    apply BitVec.eq_of_toNat_eq
    by_cases below : head.toNat < used.toNat
    · have wrapped : head.toNat + count.toNat - used.toNat < count.toNat := by omega
      rw [if_pos (signed.mpr below), if_pos wrapped, BitVec.allOnes_and]
      simp only [BitVec.toNat_add,
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      unfold SeenArgs.maxCapacity at countBound
      omega
    · have wrapped : ¬ head.toNat + count.toNat - used.toNat < count.toNat := by omega
      rw [if_neg (mt signed.mp below), if_neg wrapped]
      change (head - used + (0#64 &&& count)).toNat =
        (BitVec.ofNat 64 (head.toNat + count.toNat - used.toNat - count.toNat)).toNat
      simp only [BitVec.zero_and, BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]
      unfold SeenArgs.maxCapacity at countBound
      omega
  rw [row, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_comm]

end Libp2p.SeenTail
