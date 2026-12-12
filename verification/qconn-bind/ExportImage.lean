import Requirements.QConnBindARM64Equal
import Requirements.QConnBindX86_64Equal
import Requirements.QConnBindRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.QConnBind.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.QConnBind.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.QConnBind.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
