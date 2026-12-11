import Models.ZeroARM64
import Models.ZeroRISCV64
import Models.ZeroX86_64
import Lean.Data.Json

open Libp2p.Zero

def main : IO Unit :=
  IO.println (Lean.Json.compress (Lean.Json.mkObj [
    ("arm64", Lean.toJson (ARM64.words.flatMap fun word =>
      (List.range 4).map fun i => ((word >>> (8 * i)).truncate 8).toNat)),
    ("riscv64", Lean.toJson (RISCV64.image.map BitVec.toNat)),
    ("x86_64", Lean.toJson (X86_64.image.map UInt8.toNat))
  ]))
