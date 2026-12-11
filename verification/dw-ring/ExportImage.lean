import Requirements.DwRingARM64Equal
import Requirements.DwRingX86_64Equal
import Requirements.DwRingRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.DwRing.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.DwRing.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.DwRing.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
