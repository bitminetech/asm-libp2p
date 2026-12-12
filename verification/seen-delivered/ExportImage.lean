import Requirements.SeenDelivered
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.SeenDelivered.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.SeenDelivered.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.SeenDelivered.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
