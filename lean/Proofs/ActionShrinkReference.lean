import Reference.ActionShrink

namespace Libp2p.ActionShrink

theorem reference_count (f : Fields) :
    f.count - (f.size - f.requested) = (reference f).count := by
  change f.count - (f.size - f.requested) = f.count - f.size + f.requested
  simp [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

theorem list_accounting (f : Fields) (prefixBytes capacity : Nat)
    (layout : ListLayout f prefixBytes capacity) : LayoutAfter f prefixBytes capacity := by
  unfold LayoutAfter
  obtain ⟨prefixAligned, _, count, fit, noGrowth, requested⟩ := layout
  have actionFits : f.size ≤ f.count := BitVec.le_def.mpr (by omega)
  have width : prefixBytes + f.requested.toNat < 2^64 := by
    have h := f.count.isLt
    omega
  have value : (f.count - f.size + f.requested).toNat =
      prefixBytes + f.requested.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_sub_of_le actionFits, count]
    have difference : prefixBytes + f.size.toNat - f.size.toNat = prefixBytes := by omega
    rw [difference, Nat.mod_eq_of_lt width]
  change (f.count - f.size + f.requested).toNat = _ ∧ _ ∧ _ ∧ _
  simp only [reference, value, true_and]
  refine ⟨by omega, ?_, ?_⟩
  · rcases requested with zero | ⟨_, aligned⟩
    · simpa [zero] using prefixAligned
    · omega
  · rcases requested with zero | valid
    · exact Or.inl ⟨zero, by simp [zero]⟩
    · exact Or.inr ⟨valid, by omega⟩

end Libp2p.ActionShrink
