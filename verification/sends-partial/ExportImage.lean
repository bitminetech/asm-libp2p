import Models.SendsPartialARM64
import Models.SendsPartialX86_64
import Models.SendsPartialRISCV64
import Models.TopicAtRISCV64
import Models.PartialFlagsRISCV64
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  let arm (words : List (BitVec 32)) := words.flatMap fun w =>
    (List.range 4).map fun i => (w.toNat >>> (8 * i)) % 256
  let x86 (bytes : List UInt8) := bytes.map UInt8.toNat
  let rv (bytes : List (BitVec 8)) := bytes.map BitVec.toNat
  let image body flags topic := Json.mkObj [
    ("body", toJson body), ("flags", toJson flags), ("topic", toJson topic)]
  IO.println (Json.mkObj [
    ("arm64", image (arm SendsPartial.ARM64.words)
      (arm PartialFlags.ARM64.words) (arm TopicAt.ARM64.words)),
    ("x86_64", image (x86 SendsPartial.X86_64.image)
      (x86 PartialFlags.X86_64.image) (x86 TopicAt.X86_64.image)),
    ("riscv64", image (rv SendsPartial.RISCV64.image)
      (rv PartialFlags.RISCV64.image) (rv TopicAt.RISCV64.image))
  ]).compress
