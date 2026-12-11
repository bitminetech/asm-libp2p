import Requirements.StreamIndexARM64Equal
import Requirements.StreamIndexX86_64Equal
import Requirements.StreamIndexRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.StreamIndex.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.StreamIndex.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.StreamIndex.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
