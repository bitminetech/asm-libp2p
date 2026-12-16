import Requirements.OnStreamWriteARM64Equal
import Requirements.OnStreamWriteX86_64Equal
import Requirements.OnStreamWriteRISCV64Equal
import Lean.Data.Json

open Libp2p.OnStreamWrite Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("app-arm64", toJson (Libp2p.AppStream.ARM64.requirements.image.map UInt8.toNat)),
    ("app-x86_64", toJson (Libp2p.AppStream.X86_64.requirements.image.map UInt8.toNat)),
    ("app-riscv64", toJson (Libp2p.AppStream.RISCV64.requirements.image.map UInt8.toNat)),
    ("queue-arm64", toJson (Libp2p.StreamQueue.ARM64.requirements.image.map UInt8.toNat)),
    ("queue-x86_64", toJson (Libp2p.StreamQueue.X86_64.requirements.image.map UInt8.toNat)),
    ("queue-riscv64", toJson (Libp2p.StreamQueue.RISCV64.requirements.image.map UInt8.toNat)),
    ("abort-arm64", toJson (Libp2p.StreamAbort.ARM64.requirements.image.map UInt8.toNat)),
    ("abort-x86_64", toJson (Libp2p.StreamAbort.X86_64.requirements.image.map UInt8.toNat)),
    ("abort-riscv64", toJson (Libp2p.StreamAbort.RISCV64.requirements.image.map UInt8.toNat))]).compress
