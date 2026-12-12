import Requirements.SeenTailARM64Equal
import Requirements.SeenTailX86_64Equal
import Requirements.SeenTailRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.SeenTail.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.SeenTail.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.SeenTail.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
