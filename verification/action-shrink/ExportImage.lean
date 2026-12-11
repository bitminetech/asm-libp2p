import Requirements.ActionShrink
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.ActionShrink.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.ActionShrink.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.ActionShrink.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
