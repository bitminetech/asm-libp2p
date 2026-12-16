import Requirements.McShiftARM64Equal
import Requirements.McShiftX86_64Equal
import Requirements.McShiftRISCV64Equal
import Lean.Data.Json

open Libp2p.McShift Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("tail-arm64", toJson (Libp2p.McDropTail.ARM64.requirements.image.map UInt8.toNat)),
    ("tail-x86_64", toJson (Libp2p.McDropTail.X86_64.requirements.image.map UInt8.toNat)),
    ("tail-riscv64", toJson (Libp2p.McDropTail.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("del-arm64", toJson (Libp2p.IdxDel.ARM64.requirements.image.map UInt8.toNat)),
    ("del-x86_64", toJson (Libp2p.IdxDel.X86_64.requirements.image.map UInt8.toNat)),
    ("del-riscv64", toJson (Libp2p.IdxDel.RISCV64.requirements.image.map UInt8.toNat))]).compress
