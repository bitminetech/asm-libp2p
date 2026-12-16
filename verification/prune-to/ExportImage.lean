import Requirements.PruneToARM64Equal
import Requirements.PruneToX86_64Equal
import Requirements.PruneToRISCV64Equal
import Lean.Data.Json

open Libp2p.PruneTo Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("convert-arm64", toJson (Libp2p.BackoffSecs.ARM64.requirements.image.map UInt8.toNat)),
    ("convert-x86_64", toJson (Libp2p.BackoffSecs.X86_64.requirements.image.map UInt8.toNat)),
    ("convert-riscv64", toJson (Libp2p.BackoffSecs.RISCV64.requirements.image.map UInt8.toNat)),
    ("send-arm64", toJson (Libp2p.GSSendPrune.ARM64.requirements.image.map UInt8.toNat)),
    ("send-x86_64", toJson (Libp2p.GSSendPrune.X86_64.requirements.image.map UInt8.toNat)),
    ("send-riscv64", toJson (Libp2p.GSSendPrune.RISCV64.requirements.image.map UInt8.toNat))]).compress
