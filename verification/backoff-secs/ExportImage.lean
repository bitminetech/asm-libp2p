import Requirements.BackoffSecsARM64Equal
import Requirements.BackoffSecsX86_64Equal
import Requirements.BackoffSecsRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.BackoffSecs.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.BackoffSecs.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.BackoffSecs.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
