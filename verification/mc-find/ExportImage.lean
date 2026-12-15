import Requirements.McFindARM64Equal
import Requirements.McFindX86_64Equal
import Requirements.McFindRISCV64Equal
import Lean.Data.Json

open Libp2p.McFind Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("idx-arm64", toJson (Libp2p.IdxFind.ARM64.requirements.image.map UInt8.toNat)),
    ("idx-x86_64", toJson (Libp2p.IdxFind.X86_64.requirements.image.map UInt8.toNat)),
    ("idx-riscv64", toJson (Libp2p.IdxFind.RISCV64.requirements.image.map UInt8.toNat))]).compress
