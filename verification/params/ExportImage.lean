import Requirements.ParamsARM64Equal
import Requirements.ParamsX86_64Equal
import Requirements.ParamsRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.Params.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.Params.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.Params.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
