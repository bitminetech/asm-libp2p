import Requirements.GsReadyARM64Equal
import Requirements.GsReadyX86_64Equal
import Requirements.GsReadyRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.GsReady.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.GsReady.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.GsReady.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
