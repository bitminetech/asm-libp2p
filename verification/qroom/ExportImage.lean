import Requirements.QRoom
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.QRoom.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.QRoom.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.QRoom.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
