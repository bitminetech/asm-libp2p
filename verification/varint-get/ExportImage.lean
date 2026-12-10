import Requirements.VarintGetARM64Equal
import Requirements.VarintGetRISCV64Equal
import Requirements.VarintGetX86_64Equal
import Lean.Data.Json

open Libp2p.VarintGet

def main : IO Unit :=
  IO.println (Lean.Json.compress (Lean.Json.mkObj [
    ("arm64", Lean.toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("riscv64", Lean.toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("x86_64", Lean.toJson (X86_64.requirements.image.map UInt8.toNat))
  ]))
