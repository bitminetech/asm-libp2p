import Requirements.ListOutboundARM64Equal
import Requirements.ListOutboundX86_64Equal
import Requirements.ListOutboundRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.ListOutbound.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.ListOutbound.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.ListOutbound.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
