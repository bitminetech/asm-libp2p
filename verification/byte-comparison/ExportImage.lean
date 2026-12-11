import Lean
import Models.ByteComparisonImages

open Lean Libp2p.ByteComparison

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj [
    ("arm64", toJson (arm64Bytes.map UInt8.toNat)),
    ("x86_64", toJson (x86Bytes.map UInt8.toNat)),
    ("riscv64", toJson (riscv64Bytes.map UInt8.toNat))]
