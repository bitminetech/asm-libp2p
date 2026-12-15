import Requirements.DerDecodeARM64Equal
import Requirements.DerDecodeX86_64Equal
import Requirements.DerDecodeRISCV64Equal
import Requirements.DerGetARM64Equal
import Requirements.DerGetX86_64Equal
import Requirements.DerGetRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

private def pair (decoder integer : Discv5.Baseline.Requirements) : Json :=
  Json.mkObj [("decoder", toJson (decoder.image.map UInt8.toNat)),
              ("integer", toJson (integer.image.map UInt8.toNat))]

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", pair DerDecode.ARM64.requirements DerGet.ARM64.requirements),
    ("x86_64", pair DerDecode.X86_64.requirements DerGet.X86_64.requirements),
    ("riscv64", pair DerDecode.RISCV64.requirements DerGet.RISCV64.requirements)]).compress
