import Reference.ByteComparison

namespace Libp2p.MsIs

def bufferBytes : Nat := 136
def maximumComparedBytes : Nat := 128

/-- The connection and stream layouts share the 24-byte fixed header and the
first 136 bytes of the negotiation buffer. The comparison includes every
requested byte, including the trailing newline in a protocol proposal. -/
def isMatch (held headerBytes count : Nat) (buffer expected : ByteArray) : Bool :=
  if geometry : headerBytes ≤ held ∧ held ≤ bufferBytes ∧ held ≤ buffer.size ∧
      held - headerBytes = count ∧ count ≤ maximumComparedBytes ∧ count = expected.size then
    decide (EthLib.Base.readBytes buffer headerBytes count (by omega) =
      EthLib.Base.readBytes expected 0 count (by omega))
  else
    false

/-- The internal comparator descriptor only borrows the two aligned byte
regions. It receives the length and offset as independently bounded words. -/
def comparison (held headerBytes count : BitVec 64) : ByteComparison.Job where
  leftExtent := bufferBytes
  leftOffset := headerBytes.toNat
  rightExtent := count.toNat
  rightOffset := 0
  count := (held - headerBytes).toNat
  rightLength := count.toNat

theorem comparison_valid_iff (held headerBytes count : BitVec 64) :
    (comparison held headerBytes count).Valid ↔ headerBytes.toNat ≤ held.toNat ∧ held.toNat ≤ bufferBytes := by
  change headerBytes.toNat + (held - headerBytes).toNat ≤ bufferBytes ∧
    0 + count.toNat ≤ count.toNat ↔ _
  have bound := BitVec.isLt headerBytes
  by_cases h : headerBytes.toNat ≤ held.toNat
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)]
    omega
  · rw [BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))]
    unfold bufferBytes
    omega

private theorem read_compare_congr (left right : ByteArray) (offset n m : Nat)
    (ln : offset + n ≤ left.size) (rn : 0 + n ≤ right.size)
    (lm : offset + m ≤ left.size) (rm : 0 + m ≤ right.size) (eq : n = m) :
    decide (EthLib.Base.readBytes left offset n ln = EthLib.Base.readBytes right 0 n rn) =
      decide (EthLib.Base.readBytes left offset m lm = EthLib.Base.readBytes right 0 m rm) := by
  subst m
  rfl

theorem compare_result (held headerBytes count : BitVec 64) (buffer expected : ByteArray)
    (leftSize : buffer.size = bufferBytes) (rightSize : expected.size = count.toNat)
    (within : count.toNat ≤ maximumComparedBytes) :
    (ByteComparison.evaluate (comparison held headerBytes count) buffer expected
      leftSize rightSize).getD false =
      isMatch held.toNat headerBytes.toNat count.toNat buffer expected := by
  unfold ByteComparison.evaluate isMatch
  split
  · rename_i valid
    have geometry := (comparison_valid_iff held headerBytes count).mp valid
    have wordLen := BitVec.toNat_sub_of_le (BitVec.le_def.mpr geometry.1)
    change (if h : (held - headerBytes).toNat = count.toNat then
      some _ else some false).getD false = _
    split
    · rename_i lengthEq
      have h : headerBytes.toNat ≤ held.toNat ∧ held.toNat ≤ bufferBytes ∧
          held.toNat ≤ buffer.size ∧ held.toNat - headerBytes.toNat = count.toNat ∧
          count.toNat ≤ maximumComparedBytes ∧ count.toNat = expected.size :=
        ⟨geometry.1, geometry.2, leftSize.symm ▸ geometry.2, wordLen.symm.trans lengthEq,
          within, rightSize.symm⟩
      rw [dif_pos h]
      change decide (EthLib.Base.readBytes buffer headerBytes.toNat (held - headerBytes).toNat _ =
        EthLib.Base.readBytes expected 0 (held - headerBytes).toNat _) = _
      apply read_compare_congr <;> omega
    · rename_i different
      rw [dif_neg (fun h => different (wordLen.trans h.2.2.2.1))]
      rfl
  · rename_i invalid
    rw [dif_neg (fun h => invalid ((comparison_valid_iff held headerBytes count).mpr ⟨h.1,h.2.1⟩))]
    rfl

end Libp2p.MsIs
