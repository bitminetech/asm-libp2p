import Requirements.ScoreRejectedARM64Equal
import Requirements.ScoreRejectedX86_64Equal
import Requirements.ScoreRejectedRISCV64Equal
import Lean.Data.Json

open Libp2p.ScoreRejected Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("score-arm64", toJson (Libp2p.ScoreInvalid.ARM64.requirements.image.map UInt8.toNat)),
    ("score-x86_64", toJson (Libp2p.ScoreInvalid.X86_64.requirements.image.map UInt8.toNat)),
    ("score-riscv64", toJson (Libp2p.ScoreInvalid.RISCV64.requirements.image.map UInt8.toNat))]).compress
