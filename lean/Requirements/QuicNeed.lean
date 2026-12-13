import Lean

namespace Libp2p.QuicNeed

/-- Size of the payload allocation in the caller's action ByteList. -/
def listCapacity : Nat := 65536

/-- Encoded length of an action record, including its eight-byte padding.
The two variable-size records use the count in their own layout. -/
def recordBytes (kind count : Nat) : Option Nat :=
  match kind with
  | 1 => some (8 * ((64 + count + 7) / 8))
  | 2 => some 24
  | 3 => some 216
  | 4 | 5 => some 48
  | 6 => some 40
  | 7 => some (8 * ((32 + count + 7) / 8))
  | 8 => some 24
  | 9 | 10 => some 32
  | _ => none

/-- `available` comes from the enclosing action list, independently of the record header.
`count` represents the payload count for the variable-length layouts. -/
structure Valid (available kind size count : Nat) : Prop where
  withinAllocation : available ≤ listCapacity
  withinList : size ≤ available
  actionLayout : recordBytes kind count = some size

/-- Independent libp2p requirements for the maximum action bytes this dispatch reserves. -/
def bytesNeeded (kind size count : Nat) : Nat :=
  match kind with
  | 1 => size
  | 2 => 0
  | 3 | 4 | 5 => 16384
  | 7 => 64 + 16 * count
  | _ => 1024

theorem Valid.kindBounds {available kind size count : Nat}
    (h : Valid available kind size count) : 1 ≤ kind ∧ kind ≤ 10 := by
  have layout := h.actionLayout
  unfold recordBytes at layout
  split at layout <;> simp_all

theorem Valid.headerFits {available kind size count : Nat}
    (h : Valid available kind size count) : 16 ≤ size := by
  have layout := h.actionLayout
  unfold recordBytes at layout
  split at layout <;> simp_all <;> omega

theorem Valid.streamPayloadFits {available size count : Nat} (h : Valid available 7 size count) :
    32 + count ≤ size := by
  have layout := h.actionLayout
  simp [recordBytes] at layout
  omega

theorem Valid.sendPayloadFits {available size count : Nat} (h : Valid available 1 size count) :
    64 + count ≤ size := by
  have layout := h.actionLayout
  simp [recordBytes] at layout
  omega

theorem Valid.resultFits {available kind size count : Nat}
    (h : Valid available kind size count) : bytesNeeded kind size count < 2 ^ 64 := by
  have bound : size ≤ 65536 := Nat.le_trans h.withinList h.withinAllocation
  unfold bytesNeeded
  split
  · omega
  · decide
  · decide
  · decide
  · decide
  · have payload := h.streamPayloadFits
    omega
  · decide

/-- The caller advances by the validated record size within the same outer used span. -/
theorem nextRecordWithinList {used done kind size count : Nat}
    (cursor : done ≤ used) (h : Valid (used - done) kind size count) :
    done < done + size ∧ done + size ≤ used := by
  have nonempty := h.headerFits
  have bound := h.withinList
  omega

end Libp2p.QuicNeed
