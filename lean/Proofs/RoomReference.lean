import Reference.Room
import Proofs.ShellRoomReference

namespace Libp2p.Room

theorem saturatingSub_toNat (x y : BitVec 64) :
    (saturatingSub x y).toNat = x.toNat - y.toNat :=
  Libp2p.ShellRoom.saturatingSub_toNat x y

theorem saturatingSub_room (input : Sizing) :
    saturatingSub (saturatingSub (saturatingSub input.size 24) input.count) input.reserve =
      reference input := by
  apply BitVec.eq_of_toNat_eq
  simp only [saturatingSub_toNat, reference, headerBytes, BitVec.toNat_ofNat]
  change input.size.toNat - 24 - input.count.toNat - input.reserve.toNat =
    (input.size.toNat - (24 + input.count.toNat + input.reserve.toNat)) % (2 ^ 64)
  have fit := input.size.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem reference_fits (input : Sizing) : (reference input).toNat ≤ input.size.toNat := by
  rw [← saturatingSub_room]
  simp only [saturatingSub_toNat]
  omega

theorem reference_underflow (input : Sizing)
    (short : input.size.toNat < headerBytes + input.count.toNat + input.reserve.toNat) :
    reference input = 0 := by
  have zero : input.size.toNat - (headerBytes + input.count.toNat + input.reserve.toNat) = 0 := by omega
  simp [reference, zero]

private def boundaryVectors : List (Sizing × BitVec 64) :=
  [(⟨24, 0, 0⟩, 0), (⟨23, 0, 0⟩, 0), (⟨4119, 0, 4096⟩, 0),
   (⟨4120, 0, 4096⟩, 0), (⟨4121, 0, 4096⟩, 1),
   (⟨8192, 96, 4096⟩, 3976), (⟨80, 56, 0⟩, 0), (⟨80, 57, 0⟩, 0),
   (⟨80, -1, 64⟩, 0), (⟨80, 0, -1⟩, 0), (⟨-1, -1, -1⟩, 0),
   (⟨-1, 0, 0⟩, -25)]

theorem boundary_vectors : boundaryVectors.all (fun (input, expect) => reference input == expect) = true := by
  decide +kernel

end Libp2p.Room
