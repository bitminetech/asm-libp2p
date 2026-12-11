import Requirements.SeenArgsARM64Equal
import Requirements.SeenArgsX86_64Equal
import Requirements.SeenArgsRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.SeenArgs.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.SeenArgs.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.SeenArgs.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
