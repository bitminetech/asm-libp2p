import Requirements.CheckAddrARM64Equal
import Requirements.CheckAddrX86_64Equal
import Requirements.CheckAddrRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.CheckAddr.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.CheckAddr.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.CheckAddr.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
