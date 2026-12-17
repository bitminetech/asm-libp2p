import Requirements.McPutARM64Equal
import Requirements.McPutX86_64Equal
import Requirements.McPutRISCV64Equal
import Lean.Data.Json

open Libp2p.McPut Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("mc_drop_tail-arm64", toJson (Libp2p.McDropTail.ARM64.requirements.image.map UInt8.toNat)),
    ("mc_drop_tail-x86_64", toJson (Libp2p.McDropTail.X86_64.requirements.image.map UInt8.toNat)),
    ("mc_drop_tail-riscv64", toJson (Libp2p.McDropTail.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("idx_del-arm64", toJson (Libp2p.IdxDel.ARM64.requirements.image.map UInt8.toNat)),
    ("idx_del-x86_64", toJson (Libp2p.IdxDel.X86_64.requirements.image.map UInt8.toNat)),
    ("idx_del-riscv64", toJson (Libp2p.IdxDel.RISCV64.requirements.image.map UInt8.toNat)),
    ("idx_add-arm64", toJson (Libp2p.IdxAdd.ARM64.requirements.image.map UInt8.toNat)),
    ("idx_add-x86_64", toJson (Libp2p.IdxAdd.X86_64.requirements.image.map UInt8.toNat)),
    ("idx_add-riscv64", toJson (Libp2p.IdxAdd.RISCV64.requirements.image.map UInt8.toNat))]).compress
