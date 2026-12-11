import Proofs.Baseline
import Models.PendARM64
import Models.PendX86_64
import Models.PendRISCV64
import Models.SlotARM64
import Models.SlotX86_64
import Models.SlotRISCV64
import Lean.Data.Json

open Lean Libp2p

-- These example placements choose the template bytes. Linked verification
-- instantiates the displacement at each actual, independently resolved edge.
@[reducible] private def arm : Pend.ARM64.Placement := ⟨-0x90, by decide +kernel⟩
@[reducible] private def x86 : Pend.X86_64.Placement := ⟨-0x80, by decide +kernel⟩
@[reducible] private def rv : Pend.RISCV64.Placement := ⟨-0x80, by decide +kernel⟩

private def image (bytes leaf : List UInt8) (calleeDelta : Int) (callOffset : Nat) : Json :=
  Json.mkObj [("wrapper", toJson (bytes.map UInt8.toNat)),
    ("callee", toJson (leaf.map UInt8.toNat)), ("template_delta", toJson calleeDelta),
    ("call_offset", toJson callOffset)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (Discv5.Baseline.arm64Image (@Pend.ARM64.words arm))
      (Discv5.Baseline.arm64Image Slot.ARM64.words) (-0x90) 40),
    ("x86_64", image (@Pend.X86_64.image x86) Slot.X86_64.image (-0x80) 48),
    ("riscv64", image ((@Pend.RISCV64.image rv).map UInt8.ofBitVec)
      (Slot.RISCV64.image.map UInt8.ofBitVec) (-0x80) 28)
  ]).compress
