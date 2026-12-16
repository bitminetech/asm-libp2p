import Requirements.StreamAbortARM64Equal
import Requirements.StreamAbortX86_64Equal
import Requirements.StreamAbortRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamAbort Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("reset-arm64", toJson (Libp2p.StreamReset.ARM64.requirements.image.map UInt8.toNat)),
    ("reset-x86_64", toJson (Libp2p.StreamReset.X86_64.requirements.image.map UInt8.toNat)),
    ("reset-riscv64", toJson (Libp2p.StreamReset.RISCV64.requirements.image.map UInt8.toNat))]).compress
