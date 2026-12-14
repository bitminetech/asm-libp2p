import Models.OutDropARM64
import Models.OutDropX86_64
import Models.OutDropRISCV64
import Models.CopyRISCV64
import Lean.Data.Json

open Libp2p Lean

private def armBytes (words : List (BitVec 32)) : List Nat :=
  words.flatMap fun (word : BitVec 32) => (List.range 4).map fun offset => (word >>> (8 * offset)).toNat % 256

private def image (drop copy : List Nat) : Json :=
  Json.mkObj [("libp2p_out_drop", toJson drop), ("libp2p_copy", toJson copy)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (armBytes OutDrop.ARM64.words) (armBytes Copy.ARM64.words)),
    ("x86_64", image (OutDrop.X86_64.image.map UInt8.toNat) (Copy.X86_64.image.map UInt8.toNat)),
    ("riscv64", image (OutDrop.RISCV64.image.map BitVec.toNat) (Copy.RISCV64.image.map BitVec.toNat))
  ]).compress
