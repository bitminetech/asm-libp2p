import Requirements.WakeAtARM64Equal
import Requirements.WakeAtX86_64Equal
import Requirements.WakeAtRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.WakeAt.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.WakeAt.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.WakeAt.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
