import Requirements.ScoreDeliveryARM64Equal
import Requirements.ScoreDeliveryX86_64Equal
import Requirements.ScoreDeliveryRISCV64Equal
import Lean.Data.Json

open Libp2p.ScoreDelivery Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("counter-riscv64", toJson (Libp2p.BehaviourPenalty.RISCV64.requirements.image.map UInt8.toNat))]).compress
