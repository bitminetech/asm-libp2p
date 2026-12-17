import Requirements.OnAcceptedARM64Equal
import Requirements.OnAcceptedX86_64Equal
import Requirements.OnAcceptedRISCV64Equal
import Lean.Data.Json

open Libp2p.OnAccepted Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("conn_new-arm64", toJson (Libp2p.ConnNew.ARM64.requirements.image.map UInt8.toNat)),
    ("conn_new-x86_64", toJson (Libp2p.ConnNew.X86_64.requirements.image.map UInt8.toNat)),
    ("conn_new-riscv64", toJson (Libp2p.ConnNew.RISCV64.requirements.image.map UInt8.toNat)),
    ("conn_free-arm64", toJson (Libp2p.ConnFree.ARM64.requirements.image.map UInt8.toNat)),
    ("conn_free-x86_64", toJson (Libp2p.ConnFree.X86_64.requirements.image.map UInt8.toNat)),
    ("conn_free-riscv64", toJson (Libp2p.ConnFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-arm64", toJson (Libp2p.AllocSlot.ARM64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-x86_64", toJson (Libp2p.AllocSlot.X86_64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-riscv64", toJson (Libp2p.AllocSlot.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_alloc-arm64", toJson (Libp2p.HeapAlloc.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_alloc-x86_64", toJson (Libp2p.HeapAlloc.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_alloc-riscv64", toJson (Libp2p.HeapAlloc.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
