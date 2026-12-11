import Models.PeerOtherARM64
import Models.PeerOtherX86_64
import Models.PeerOtherRISCV64
import Lean.Data.Json

open Libp2p.PeerOther Lean

def main : IO Unit := do
  let arm := ARM64.words.flatMap fun w => ([0, 8, 16, 24] : List Nat).map
    fun shift => (w.toNat / (2 ^ shift)) % 256
  let x86 := X86_64.image.map UInt8.toNat
  let rv := RISCV64.image.map BitVec.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
