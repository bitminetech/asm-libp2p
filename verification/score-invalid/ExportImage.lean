import Requirements.ScoreInvalidARM64Equal
import Requirements.ScoreInvalidX86_64Equal
import Requirements.ScoreInvalidRISCV64Equal
import Lean.Data.Json

open Libp2p.ScoreInvalid Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
