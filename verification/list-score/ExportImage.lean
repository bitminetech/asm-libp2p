import Requirements.ListScoreARM64Equal
import Requirements.ListScoreX86_64Equal
import Requirements.ListScoreRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.ListScore.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.ListScore.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.ListScore.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
