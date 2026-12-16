import Requirements.StreamNewARM64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.StreamNewRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamNew Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("slot-arm64", toJson (Libp2p.AllocSlot.ARM64.requirements.image.map UInt8.toNat)),
    ("slot-x86_64", toJson (Libp2p.AllocSlot.X86_64.requirements.image.map UInt8.toNat)),
    ("slot-riscv64", toJson (Libp2p.AllocSlot.RISCV64.requirements.image.map UInt8.toNat))]).compress
