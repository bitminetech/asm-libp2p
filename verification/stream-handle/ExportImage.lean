import Proofs.Baseline
import Models.StreamHandleARM64
import Models.StreamHandleX86_64
import Models.StreamHandleRISCV64
import Lean.Data.Json

open Lean Libp2p

-- These example placements choose the template bytes. Linked verification
-- instantiates the displacement at each actual, independently resolved edge.
@[reducible] private def arm : StreamHandle.ARM64.Placement := ⟨-0x7560, by decide +kernel⟩
@[reducible] private def x86 : StreamHandle.X86_64.Placement := ⟨-0x7900, by decide +kernel⟩
@[reducible] private def rv : StreamHandle.RISCV64.Placement := ⟨-0x5480, by decide +kernel⟩

private def image (bytes leaf : List UInt8) (calleeDelta : Int) (callOffset : Nat) : Json :=
  Json.mkObj [("wrapper", toJson (bytes.map UInt8.toNat)),
    ("callee", toJson (leaf.map UInt8.toNat)), ("template_delta", toJson calleeDelta),
    ("call_offset", toJson callOffset)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (Discv5.Baseline.arm64Image (@StreamHandle.ARM64.words arm))
      (Discv5.Baseline.arm64Image Handle.ARM64.words) (-0x7560) 44),
    ("x86_64", image (@StreamHandle.X86_64.image x86) Handle.X86_64.image (-0x7900) 44),
    ("riscv64", image ((@StreamHandle.RISCV64.image rv).map UInt8.ofBitVec)
      (Handle.RISCV64.image.map UInt8.ofBitVec) (-0x5480) 34)
  ]).compress
