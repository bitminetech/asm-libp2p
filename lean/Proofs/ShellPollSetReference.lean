import Reference.ShellPollSet

namespace Libp2p.ShellPollSet

theorem record_bounds {layout : Layout} {array index : BitVec 64} {accessible owned}
    (borrow : ArrayBorrow layout array index accessible owned) :
    ∃ count, index.toNat < count ∧
      (baseAddress layout array index).toNat = array.toNat + index.toNat * layout.stride ∧
      (baseAddress layout array index).toNat + layout.stride ≤ array.toNat + count * layout.stride ∧
      array.toNat + count * layout.stride ≤ 2 ^ 64 ∧
      (baseAddress layout array index).toNat % 8 = 0 := by
  obtain ⟨count, selected, fits, _⟩ := borrow.extent
  have aligned := borrow.aligned
  refine ⟨count, selected, ?_, ?_, fits, ?_⟩ <;>
    cases layout <;>
    simp only [baseAddress, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      Libp2p.ShellPollEvents.Layout.shift, Libp2p.ShellPollEvents.Layout.stride] at * <;> omega

theorem fields_inside (layout : Layout) :
    socketWidth layout + 2 = layout.reventsOffset ∧
    layout.reventsOffset + 2 ≤ layout.stride := by
  cases layout <;> decide

theorem padding_after_fields :
    ∀ i : Fin 4, (Libp2p.ShellPollEvents.Layout.windows).reventsOffset + 2 ≤ 12 + i.val ∧
      12 + i.val < (Libp2p.ShellPollEvents.Layout.windows).stride := by
  decide

end Libp2p.ShellPollSet
