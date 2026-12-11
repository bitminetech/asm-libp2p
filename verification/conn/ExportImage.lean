import Proofs.Baseline
import Models.ConnARM64
import Models.ConnX86_64
import Models.ConnRISCV64
import Models.SlotARM64
import Models.SlotX86_64
import Models.SlotRISCV64
import Lean.Data.Json

open Lean Libp2p

-- These example placements choose the template bytes. Linked verification
-- instantiates the displacement at each actual, independently resolved edge.
@[reducible] private def arm : Conn.ARM64.Placement := ⟨-0x50, by decide +kernel⟩
@[reducible] private def x86 : Conn.X86_64.Placement := ⟨-0x40, by decide +kernel⟩
@[reducible] private def rv : Conn.RISCV64.Placement := ⟨-0x50, by decide +kernel⟩

private def image (bytes leaf : List UInt8) (calleeDelta : Int) (callOffset : Nat) : Json :=
  Json.mkObj [("wrapper", toJson (bytes.map UInt8.toNat)),
    ("callee", toJson (leaf.map UInt8.toNat)), ("template_delta", toJson calleeDelta),
    ("call_offset", toJson callOffset)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (Discv5.Baseline.arm64Image (@Conn.ARM64.words arm))
      (Discv5.Baseline.arm64Image Slot.ARM64.words) (-0x50) 40),
    ("x86_64", image (@Conn.X86_64.image x86) Slot.X86_64.image (-0x40) 48),
    ("riscv64", image ((@Conn.RISCV64.image rv).map UInt8.ofBitVec)
      (Slot.RISCV64.image.map UInt8.ofBitVec) (-0x50) 28)
  ]).compress
