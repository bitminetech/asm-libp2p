import Models.ByteEqualityARM64
import Models.ByteEqualityRISCV64
import Models.ByteEqualityX86_64
import Lean.Data.Json

open Libp2p.ByteEquality

def main : IO Unit :=
  IO.println (Lean.Json.compress (Lean.Json.mkObj [
    ("arm64", Lean.toJson (ARM64.words.flatMap fun word =>
      (List.range 4).map fun i => ((word >>> (8 * i)).truncate 8).toNat)),
    ("riscv64", Lean.toJson (RISCV64.image.map BitVec.toNat)),
    ("x86_64", Lean.toJson (X86_64.image.map UInt8.toNat))
  ]))
