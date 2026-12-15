import Requirements.DerEncodeARM64Equal
import Requirements.DerEncodeX86_64Equal
import Requirements.DerEncodeRISCV64Equal
import Requirements.DerIntARM64Equal
import Requirements.DerIntX86_64Equal
import Requirements.DerIntRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

private def pair (encoder integer : Discv5.Baseline.Requirements) : Json :=
  Json.mkObj [("encoder", toJson (encoder.image.map UInt8.toNat)),
              ("integer", toJson (integer.image.map UInt8.toNat))]

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", pair DerEncode.ARM64.requirements DerInt.ARM64.requirements),
    ("x86_64", pair DerEncode.X86_64.requirements DerInt.X86_64.requirements),
    ("riscv64", pair DerEncode.RISCV64.requirements DerInt.RISCV64.requirements)]).compress
