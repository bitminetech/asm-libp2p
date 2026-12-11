import Reference.Peer
import Proofs.SlotReference

namespace Libp2p.Peer

theorem candidate_bounds {extent : Nat} {g : Geometry} (valid : Valid extent g)
    (readHeader : Nat → BitVec 64) (handle : BitVec 64)
    (live : BitVec.ofNat 64 (Slot.lookup (slotTable g) readHeader handle) ≠ 0) :
    let offset := Slot.lookup (slotTable g) readHeader handle
    0 < offset ∧ offset % 8 = 0 ∧ offset + 8 ≤ extent ∧ offset < 2^64 := by
  unfold Slot.lookup at live ⊢
  by_cases indexed : Slot.Handle.index handle < (slotTable g).count
  · rw [if_pos indexed] at live ⊢
    dsimp only at live ⊢
    by_cases matching :
        Slot.Header.generation (readHeader (Slot.recordOffset (slotTable g) (Slot.Handle.index handle))) =
          Slot.Handle.generation handle ∧
        Slot.Header.live (readHeader (Slot.recordOffset (slotTable g) (Slot.Handle.index handle))) ≠ 0
    · rw [if_pos matching]
      exact Slot.record_range (slotTable g) (valid_slot valid) indexed
    · rw [if_neg matching] at live
      exact (live rfl).elim
  · rw [if_neg indexed] at live
    exact (live rfl).elim

theorem checked_result_word {extent : Nat} {g : Geometry} (valid : Valid extent g)
    (readHeader : Nat → BitVec 64) (handle : BitVec 64) :
    let raw := Slot.lookup (slotTable g) readHeader handle
    let word := BitVec.ofNat 64 raw
    BitVec.ofNat 64 (lookup g readHeader handle) =
      if word = 0 then 0 else
        if Slot.Header.live (readHeader word.toNat) = connected.toNat then word else 0 := by
  dsimp only
  rw [lookup_eq_slot_then_connected valid]
  let raw := Slot.lookup (slotTable g) readHeader handle
  change BitVec.ofNat 64 (validateConnected readHeader raw) =
    if BitVec.ofNat 64 raw = 0 then 0 else
      if Slot.Header.live (readHeader (BitVec.ofNat 64 raw).toNat) = connected.toNat
        then BitVec.ofNat 64 raw else 0
  have fits : raw < 2^64 := by
    unfold raw Slot.lookup
    split
    · rename_i indexed
      dsimp only
      split
      · exact (Slot.record_range (slotTable g) (valid_slot valid) indexed).2.2.2
      · decide
    · decide
  have valEq : (BitVec.ofNat 64 raw).toNat = raw := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have zeroEq : BitVec.ofNat 64 raw = 0 ↔ raw = 0 := by
    constructor
    · intro e
      simpa only [valEq] using congrArg BitVec.toNat e
    · intro e
      rw [e]
      rfl
  unfold validateConnected
  simp only [valEq, zeroEq]
  split <;> simp <;> split <;> rfl

end Libp2p.Peer
