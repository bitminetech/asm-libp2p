import Requirements.ConnNewARM64Equal
import Requirements.ConnNewX86_64Equal
import Requirements.ConnNewRISCV64Equal
import Lean.Data.Json

open Libp2p.ConnNew Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("slot-arm64", toJson (Libp2p.AllocSlot.ARM64.requirements.image.map UInt8.toNat)),
    ("slot-x86_64", toJson (Libp2p.AllocSlot.X86_64.requirements.image.map UInt8.toNat)),
    ("slot-riscv64", toJson (Libp2p.AllocSlot.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap-arm64", toJson (Libp2p.HeapAlloc.ARM64.requirements.image.map UInt8.toNat)),
    ("heap-x86_64", toJson (Libp2p.HeapAlloc.X86_64.requirements.image.map UInt8.toNat)),
    ("heap-riscv64", toJson (Libp2p.HeapAlloc.RISCV64.requirements.image.map UInt8.toNat))]).compress
