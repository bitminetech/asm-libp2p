import Requirements.StreamAtARM64Equal
import Requirements.StreamAtX86_64Equal
import Requirements.StreamAtRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.StreamAt.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.StreamAt.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.StreamAt.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
