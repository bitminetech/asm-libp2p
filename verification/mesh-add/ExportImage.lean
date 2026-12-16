import Requirements.MeshAddARM64Equal
import Requirements.MeshAddX86_64Equal
import Requirements.MeshAddRISCV64Equal
import Lean.Data.Json

open Libp2p.MeshAdd Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("graft-arm64", toJson (Libp2p.GSSendGraft.ARM64.requirements.image.map UInt8.toNat)),
    ("graft-x86_64", toJson (Libp2p.GSSendGraft.X86_64.requirements.image.map UInt8.toNat)),
    ("graft-riscv64", toJson (Libp2p.GSSendGraft.RISCV64.requirements.image.map UInt8.toNat))]).compress
