import Reference.ShellPollEvents

namespace Libp2p.ShellPollEvents

theorem field_in_array {layout : Layout} {array index : BitVec 64}
    (extent : ArrayExtent layout array index) :
    ∃ count : Nat, array.toNat + count * layout.stride ≤ 2 ^ 64 ∧
      offset layout index.toNat + 2 ≤ count * layout.stride := by
  obtain ⟨count, inside, fits⟩ := extent.bounded
  refine ⟨count, fits, ?_⟩
  cases layout <;> simp_all [offset, Layout.stride, Layout.shift, Layout.reventsOffset] <;> omega

theorem address_exact {layout : Layout} {array index : BitVec 64}
    (extent : ArrayExtent layout array index) :
    (address layout array index).toNat = array.toNat + offset layout index.toNat := by
  obtain ⟨count, fits, inside⟩ := field_in_array extent
  cases layout <;>
    simp only [address, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat, offset, Layout.stride, Layout.shift, Layout.reventsOffset] at * <;> omega

theorem address_even {layout : Layout} {array index : BitVec 64}
    (extent : ArrayExtent layout array index) :
    (address layout array index).toNat % 2 = 0 := by
  have aligned := extent.aligned
  rw [address_exact extent]
  cases layout <;> simp [offset, Layout.stride, Layout.shift, Layout.reventsOffset] <;> omega

theorem output_high_zero (field : BitVec 16) : (output field).toNat < 2 ^ 16 := by
  simp [output, BitVec.toNat_setWidth]
  omega

end Libp2p.ShellPollEvents
