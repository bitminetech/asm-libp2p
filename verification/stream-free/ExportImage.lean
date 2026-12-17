import Requirements.StreamFreeARM64Equal
import Requirements.StreamFreeX86_64Equal
import Requirements.StreamFreeRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamFree Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("stream_reset-arm64", toJson (Libp2p.StreamReset.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_reset-x86_64", toJson (Libp2p.StreamReset.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_reset-riscv64", toJson (Libp2p.StreamReset.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat))])
