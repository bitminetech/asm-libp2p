import Requirements.PBSizeARM64Equal
import Requirements.PBSizeX86_64Equal
import Requirements.PBSizeRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.PBSize.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.PBSize.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.PBSize.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
