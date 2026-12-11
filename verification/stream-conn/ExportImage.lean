import Requirements.StreamConnARM64Equal
import Requirements.StreamConnX86_64Equal
import Requirements.StreamConnRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.StreamConn.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.StreamConn.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.StreamConn.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
