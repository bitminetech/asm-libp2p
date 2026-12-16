import Requirements.ScoreValidARM64Equal
import Requirements.ScoreValidX86_64Equal
import Requirements.ScoreValidRISCV64Equal
import Lean.Data.Json

open Libp2p.ScoreValid Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("score-arm64", toJson (Libp2p.ScoreDelivery.ARM64.requirements.image.map UInt8.toNat)),
    ("score-x86_64", toJson (Libp2p.ScoreDelivery.X86_64.requirements.image.map UInt8.toNat)),
    ("score-riscv64", toJson (Libp2p.ScoreDelivery.RISCV64.requirements.image.map UInt8.toNat))]).compress
