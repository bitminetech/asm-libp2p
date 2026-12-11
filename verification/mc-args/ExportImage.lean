import Requirements.McArgsARM64Equal
import Requirements.McArgsX86_64Equal
import Requirements.McArgsRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.McArgs.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.McArgs.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.McArgs.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
