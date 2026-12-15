import Requirements.StreamResetARM64Equal
import Requirements.StreamResetX86_64Equal
import Requirements.StreamResetRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamReset Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("heap-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
