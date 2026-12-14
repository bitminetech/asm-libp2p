import Lean
import Models.PeerFindARM64
import Models.PeerFindX86_64
import Models.PeerFindRISCV64

open Lean Libp2p.PeerFind

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj [
    ("arm64", toJson (ARM64.words.flatMap fun word =>
      (List.range 4).map fun i => (word.toNat >>> (8 * i)) % 256)),
    ("x86_64", toJson (X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.image.map BitVec.toNat))]
