import Models.QCloseARM64
import Models.QCloseX86_64
import Models.QCloseRISCV64
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  let arm := QClose.ARM64.words.flatMap fun (w : BitVec 32) =>
    (List.range 4).map fun i => (w.toNat >>> (8 * i)) % 256
  let image close event := Json.mkObj [("close", toJson close), ("event", toJson event)]
  IO.println (Json.mkObj [
    ("arm64", image arm (QEvent.ARM64.words.flatMap fun (w : BitVec 32) =>
      (List.range 4).map fun i => (w.toNat >>> (8 * i)) % 256)),
    ("x86_64", image (QClose.X86_64.image.map UInt8.toNat) (QEvent.X86_64.image.map UInt8.toNat)),
    ("riscv64", image (QClose.RISCV64.image.map BitVec.toNat) (QEvent.RISCV64.image.map BitVec.toNat))
  ]).compress
