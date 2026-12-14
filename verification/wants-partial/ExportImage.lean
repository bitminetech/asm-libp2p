import Models.WantsPartialARM64
import Models.WantsPartialX86_64
import Models.WantsPartialRISCV64
import Models.TopicAtRISCV64
import Models.PartialFlagsRISCV64
import Models.SeenDeliveredARM64
import Models.SeenDeliveredX86_64
import Models.SeenDeliveredRISCV64
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  let arm (words : List (BitVec 32)) := words.flatMap fun w =>
    (List.range 4).map fun i => (w.toNat >>> (8 * i)) % 256
  let x86 (bytes : List UInt8) := bytes.map UInt8.toNat
  let rv (bytes : List (BitVec 8)) := bytes.map BitVec.toNat
  let image body flags topic seen := Json.mkObj [
    ("body", toJson body), ("flags", toJson flags), ("topic", toJson topic), ("seen", toJson seen)]
  IO.println (Json.mkObj [
    ("arm64", image (arm WantsPartial.ARM64.words)
      (arm PartialFlags.ARM64.words) (arm TopicAt.ARM64.words) (arm SeenDelivered.ARM64.words)),
    ("x86_64", image (x86 WantsPartial.X86_64.image)
      (x86 PartialFlags.X86_64.image) (x86 TopicAt.X86_64.image) (x86 SeenDelivered.X86_64.image)),
    ("riscv64", image (rv WantsPartial.RISCV64.image)
      (rv PartialFlags.RISCV64.image) (rv TopicAt.RISCV64.image) (rv SeenDelivered.RISCV64.image))
  ]).compress
