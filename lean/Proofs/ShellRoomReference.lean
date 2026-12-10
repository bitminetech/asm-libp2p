import Reference.ShellRoom
import Init.Data.BitVec.Lemmas
import Init.Omega

namespace Libp2p.ShellRoom

theorem saturatingSub_toNat (x y : BitVec 64) :
    (saturatingSub x y).toNat = x.toNat - y.toNat := by
  unfold saturatingSub
  split
  · have h := BitVec.lt_def.mp ‹x < y›
    change 0 = _
    omega
  · exact BitVec.toNat_sub_of_le (Nat.le_of_not_gt (fun h => ‹¬ x < y› (BitVec.lt_def.mpr h)))

theorem saturatingSub_twice (h : Header) :
    saturatingSub (saturatingSub h.size h.offset) h.count = reference h := by
  apply BitVec.eq_of_toNat_eq
  rw [saturatingSub_toNat, saturatingSub_toNat]
  unfold reference
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := h.size.isLt
  omega

theorem reference_underflow (h : Header) (invalid : h.size.toNat < h.offset.toNat + h.count.toNat) :
    reference h = 0 := by
  have zero : h.size.toNat - h.offset.toNat - h.count.toNat = 0 := by omega
  simp [reference, zero]

theorem reference_fits (h : Header) :
    (reference h).toNat ≤ h.size.toNat := by
  rw [← saturatingSub_twice, saturatingSub_toNat, saturatingSub_toNat]
  omega

private def boundaryVectors : List (Header × BitVec 64) :=
  [(⟨24, 24, 0⟩, 0),
   (⟨80, 24, 0⟩, 56),
   (⟨80, 24, 40⟩, 16),
   (⟨80, 24, 56⟩, 0),
   (⟨80, 24, 57⟩, 0),
   (⟨80, 81, 0⟩, 0),
   (⟨80, -1, 32⟩, 0),
   (⟨80, 24, -1⟩, 0),
   (⟨-1, -9, 16⟩, 0),
   (⟨-1, -17, 8⟩, 8),
   (⟨0, 0, 0⟩, 0)]

/-- Boundary inputs also exercised through the linked shell runner. -/
theorem boundary_vectors : boundaryVectors.all (fun (h, expected) => reference h == expected) = true := by
  decide +kernel

end Libp2p.ShellRoom
