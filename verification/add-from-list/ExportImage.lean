import Requirements.AddFromListARM64Equal
import Requirements.AddFromListX86_64Equal
import Requirements.AddFromListRISCV64Equal
import Lean.Data.Json

open Libp2p.AddFromList Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("insert-arm64", toJson (Libp2p.MeshAdd.ARM64.requirements.image.map UInt8.toNat)),
    ("insert-x86_64", toJson (Libp2p.MeshAdd.X86_64.requirements.image.map UInt8.toNat)),
    ("insert-riscv64", toJson (Libp2p.MeshAdd.RISCV64.requirements.image.map UInt8.toNat))]).compress
