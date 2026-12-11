import Reference.WakeAt

namespace Libp2p.WakeAt

theorem deadline_eq (current proposed : BitVec 64) :
    deadline current proposed = if proposed < current then proposed else current := by
  unfold deadline
  by_cases earlier : proposed < current
  · rw [if_pos earlier, Nat.min_eq_right (Nat.le_of_lt (BitVec.lt_def.mp earlier))]
    exact BitVec.ofNat_toNat 64 proposed
  · rw [if_neg earlier, Nat.min_eq_left (Nat.le_of_not_gt (fun h => earlier (BitVec.lt_def.mpr h)))]
    exact BitVec.ofNat_toNat 64 current

theorem deadline_toNat (current proposed : BitVec 64) :
    (deadline current proposed).toNat = min current.toNat proposed.toNat := by
  rw [deadline_eq]
  split <;> rename_i h
  · rw [Nat.min_eq_right (Nat.le_of_lt (BitVec.lt_def.mp h))]
  · rw [Nat.min_eq_left (Nat.le_of_not_gt (fun lt => h (BitVec.lt_def.mpr lt)))]

theorem scratch_words_disjoint (scratch : BitVec 64) :
    ∀ address, InWord address (scratch + 16) → ¬ InWord address (scratch + 24) := by
  intro address ⟨i, hi⟩ ⟨j, hj⟩
  have noOverlap : ∀ i j : Fin 8, 16#64 + BitVec.ofNat 64 i.val ≠
      24#64 + BitVec.ofNat 64 j.val := by decide +kernel
  apply noOverlap i j
  have overlap := hi.symm.trans hj
  rw [show scratch + 16 + BitVec.ofNat 64 i.val =
    (16 + BitVec.ofNat 64 i.val) + scratch by ac_rfl,
    show scratch + 24 + BitVec.ofNat 64 j.val =
    (24 + BitVec.ofNat 64 j.val) + scratch by ac_rfl] at overlap
  have adjusted := congrArg (fun word => word - scratch) overlap
  simpa only [BitVec.add_sub_cancel] using adjusted

theorem alignedCallerWord (base : BitVec 64) (h : base.toNat % 8 = 0)
    (offset : BitVec 64) (aligned : offset.toNat % 8 = 0) :
    (base + offset).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]
  omega

/-- Slots are inside live storage and start beyond the caller's reserved prefix. -/
theorem reviewedCallerExtents :
    (32 + 8 ≤ 56 ∧ 96 + 8 ≤ 112 ∧ 112 + 8 ≤ 128) ∧
      (16 + 8 ≤ 24 ∧ 24 + 8 ≤ 608928) ∧
      (0x618 + 8 ≤ 0x628 ∧ 0x628 + 8 ≤ 0x630) := by decide +kernel

end Libp2p.WakeAt
