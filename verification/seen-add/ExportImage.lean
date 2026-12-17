import Requirements.SeenAddARM64Equal
import Requirements.SeenAddX86_64Equal
import Requirements.SeenAddRISCV64Equal
import Lean.Data.Json

open Libp2p.SeenAdd Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("seen_drop_tail-arm64", toJson (Libp2p.SeenDropTail.ARM64.requirements.image.map UInt8.toNat)),
    ("seen_drop_tail-x86_64", toJson (Libp2p.SeenDropTail.X86_64.requirements.image.map UInt8.toNat)),
    ("seen_drop_tail-riscv64", toJson (Libp2p.SeenDropTail.RISCV64.requirements.image.map UInt8.toNat)),
    ("idx_add-arm64", toJson (Libp2p.IdxAdd.ARM64.requirements.image.map UInt8.toNat)),
    ("idx_add-x86_64", toJson (Libp2p.IdxAdd.X86_64.requirements.image.map UInt8.toNat)),
    ("idx_add-riscv64", toJson (Libp2p.IdxAdd.RISCV64.requirements.image.map UInt8.toNat))]).compress
