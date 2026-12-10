import Models.VarintGetARM64
import Models.VarintGetRISCV64
import Models.VarintGetX86_64
import Lean.Data.Json

open Libp2p.VarintGet

private def armBytes : List Nat :=
  ARM64.image.flatMap fun word =>
    (List.range 4).map fun index => ((word >>> (index * 8)).setWidth 8).toNat

def main : IO Unit :=
  IO.println (Lean.Json.compress (Lean.Json.mkObj [
    ("arm64", Lean.toJson armBytes),
    ("riscv64", Lean.toJson (RISCV64.image.map UInt8.toNat)),
    ("x86_64", Lean.toJson (X86_64.image.map UInt8.toNat))
  ]))
