import Proofs.Baseline
import Models.PeerARM64
import Models.PeerX86_64
import Models.PeerRISCV64
import Models.SlotARM64
import Models.SlotX86_64
import Models.SlotRISCV64
import Lean.Data.Json

open Lean Libp2p

-- These example placements choose the template bytes. Linked verification
-- instantiates the displacement at each actual, independently resolved edge.
@[reducible] private def arm : Peer.ARM64.Placement := ⟨-0xd0, by decide +kernel⟩
@[reducible] private def x86 : Peer.X86_64.Placement := ⟨-0xc0, by decide +kernel⟩
@[reducible] private def rv : Peer.RISCV64.Placement := ⟨-0xc0, by decide +kernel⟩

private def image (bytes leaf : List UInt8) (calleeDelta : Int) (callOffset : Nat) : Json :=
  Json.mkObj [("wrapper", toJson (bytes.map UInt8.toNat)),
    ("callee", toJson (leaf.map UInt8.toNat)), ("template_delta", toJson calleeDelta),
    ("call_offset", toJson callOffset)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (Discv5.Baseline.arm64Image (@Peer.ARM64.words arm))
      (Discv5.Baseline.arm64Image Slot.ARM64.words) (-0xd0) 44),
    ("x86_64", image (@Peer.X86_64.image x86) Slot.X86_64.image (-0xc0) 60),
    ("riscv64", image ((@Peer.RISCV64.image rv).map UInt8.ofBitVec)
      (Slot.RISCV64.image.map UInt8.ofBitVec) (-0xc0) 32)
  ]).compress
