import Reference.McArgs
import Std.Tactic.BVDecide

namespace Libp2p.McTail

abbrev entriesField := McArgs.entriesField
abbrev capacityField := McArgs.capacityField
abbrev strideField := McArgs.strideField
def headField : Nat := 1544
def usedField : Nat := 1552

structure Layout (extent entries count index stride head used : Nat) : Prop where
  table : McArgs.Layout extent entries count index stride
  headBound : head < count
  usedBound : used ≤ count

def tailIndex (count head used : Nat) : Nat :=
  (head + count - used) % count

/-- The oldest occupied entry precedes the next insertion position by the used count. -/
def result (entries count stride head used : Nat) : Nat × Nat :=
  if used = 0 then (0, 0) else
    let row := tailIndex count head used
    (entries + row * stride, row)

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

theorem fieldsFit {extent entries count index stride head used : Nat}
    (layout : Layout extent entries count index stride head used) :
    entriesField + 8 ≤ extent ∧ capacityField + 8 ≤ extent ∧ strideField + 8 ≤ extent ∧
      headField + 8 ≤ extent ∧ usedField + 8 ≤ extent := by
  obtain ⟨entriesFit, capacityFit, _⟩ := McArgs.fieldsFit layout.table
  have strideFit := McArgs.strideFits layout.table
  have header := layout.table.entriesAfterHeader
  have ⟨_, tableFit, _⟩ := McArgs.tablesFit layout.table
  unfold McArgs.headerBytes PeerAt.stateHeaderSize at header
  unfold entriesField capacityField strideField headField usedField
  omega

theorem resultFits {extent entries count index stride head used : Nat}
    (layout : Layout extent entries count index stride head used) :
    let pair := result entries count stride head used
    if used = 0 then pair = (0, 0) else
      0 < pair.1 ∧ pair.1 % 8 = 0 ∧ pair.1 + stride ≤ index ∧
        pair.1 + stride ≤ extent ∧ pair.2 < count := by
  have inside := Nat.mod_lt (head + count - used) layout.table.nonempty
  have headerBound := layout.table.entriesAfterHeader
  have aligned := layout.table.entriesAligned
  have indexStart := layout.table.indexStart
  have ⟨_, tableFit, _⟩ := McArgs.tablesFit layout.table
  have strideAligned := (McArgs.strideProperties layout.table).2.2
  unfold McArgs.headerBytes PeerAt.stateHeaderSize at headerBound
  unfold result tailIndex
  split
  · rfl
  · let row := (head + count - used) % count
    change 0 < entries + row * stride ∧ (entries + row * stride) % 8 = 0 ∧
      entries + row * stride + stride ≤ index ∧
      entries + row * stride + stride ≤ extent ∧ row < count
    have mult := Nat.mul_le_mul_right stride (show row + 1 ≤ count by omega)
    rw [Nat.add_mul, Nat.one_mul] at mult
    refine ⟨by omega, ?_, by omega, by omega, inside⟩
    rw [Nat.add_mod, Nat.mul_mod row stride, aligned, strideAligned]
    simp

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

def adjustedRow (count head used : BitVec 64) : BitVec 64 :=
  let delta := head - used
  delta + (signMask delta &&& count)

theorem adjustedRow_eq (count head used : BitVec 64)
    (countBound : count.toNat ≤ McArgs.maxCapacity)
    (headBound : head.toNat < count.toNat) (usedBound : used.toNat ≤ count.toNat) :
    adjustedRow count head used = BitVec.ofNat 64 (tailIndex count.toNat head.toNat used.toNat) := by
  unfold adjustedRow tailIndex
  rw [wrap_once headBound]
  have signed : 2^63 ≤ (head - used).toNat ↔ head.toNat < used.toNat := by
    rw [BitVec.toNat_sub]
    unfold McArgs.maxCapacity at countBound
    omega
  show
      head - used + (signMask (head - used) &&& count) =
        BitVec.ofNat 64
          (if head.toNat + count.toNat - used.toNat < count.toNat then
             head.toNat + count.toNat - used.toNat
           else head.toNat + count.toNat - used.toNat - count.toNat)
  rw [signMask_eq]
  apply BitVec.eq_of_toNat_eq
  by_cases below : head.toNat < used.toNat
  · have wrapped : head.toNat + count.toNat - used.toNat < count.toNat := by omega
    rw [if_pos (signed.mpr below), if_pos wrapped, BitVec.allOnes_and]
    simp only [BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold McArgs.maxCapacity at countBound
    omega
  · have wrapped : ¬ head.toNat + count.toNat - used.toNat < count.toNat := by omega
    rw [if_neg (mt signed.mp below), if_neg wrapped]
    change (head - used + (0#64 &&& count)).toNat =
      (BitVec.ofNat 64 (head.toNat + count.toNat - used.toNat - count.toNat)).toNat
    simp only [BitVec.zero_and, BitVec.add_zero, BitVec.toNat_sub, BitVec.toNat_ofNat]
    unfold McArgs.maxCapacity at countBound
    omega

def scalarResult (entries count stride head used : BitVec 64) : BitVec 64 × BitVec 64 :=
  let row := adjustedRow count head used
  let mask := signMask (-used)
  ((row * stride + entries) &&& mask, row &&& mask)

theorem scalarResult_eq (entries count stride head used : BitVec 64)
    (countBound : count.toNat ≤ McArgs.maxCapacity)
    (headBound : head.toNat < count.toNat) (usedBound : used.toNat ≤ count.toNat) :
    scalarResult entries count stride head used =
      let pair := result entries.toNat count.toNat stride.toNat head.toNat used.toNat
      (BitVec.ofNat 64 pair.1, BitVec.ofNat 64 pair.2) := by
  have usedMask : signMask (-used) =
      if used.toNat = 0 then 0 else BitVec.allOnes 64 := by
    rw [signMask_eq, BitVec.toNat_neg]
    unfold McArgs.maxCapacity at countBound
    split <;> split <;> simp_all <;> omega
  unfold scalarResult result
  rw [usedMask]
  split
  · simp
  · dsimp only
    rw [BitVec.and_allOnes, BitVec.and_allOnes, adjustedRow_eq count head used countBound headBound usedBound]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [BitVec.add_comm]

theorem boundary_vectors :
    result 8192 1 88 0 0 = (0, 0) ∧
    result 8192 8 88 6 3 = (8456, 3) ∧
    result 8192 8 88 2 3 = (8808, 7) ∧
    result 8192 8 88 4 8 = (8544, 4) ∧
    result 8192 1048576 16464 0 1 = (17263746992, 1048575) := by decide

end Libp2p.McTail
