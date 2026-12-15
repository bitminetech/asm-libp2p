import Requirements.McDropTailARM64Equal
import Requirements.McDropTailX86_64Equal
import Requirements.McDropTailRISCV64Equal
import Lean.Data.Json

open Libp2p.McDropTail Lean

def main : IO Unit := do
  let arm := Lean.Json.mkObj [
    ("entry", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("idx_del", toJson (Libp2p.IdxDel.ARM64.requirements.image.map UInt8.toNat))]
  let x86 := Lean.Json.mkObj [
    ("entry", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("idx_del", toJson (Libp2p.IdxDel.X86_64.requirements.image.map UInt8.toNat))]
  let rv := Lean.Json.mkObj [
    ("entry", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("idx_del", toJson (Libp2p.IdxDel.RISCV64.requirements.image.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
