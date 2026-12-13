import Models.StreamAppendARM64
import Models.StreamAppendX86_64
import Models.StreamAppendRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.StreamAppend.ARM64.words).map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.StreamAppend.X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.StreamAppend.RISCV64.image.map BitVec.toNat))
  ]).compress
