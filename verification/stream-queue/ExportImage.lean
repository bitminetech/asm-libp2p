import Requirements.StreamQueueARM64Equal
import Requirements.StreamQueueX86_64Equal
import Requirements.StreamQueueRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamQueue Lean

def main : IO Unit := do
  let arm := Lean.Json.mkObj [
    ("entry", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.ARM64.requirements.image.map UInt8.toNat))]
  let x86 := Lean.Json.mkObj [
    ("entry", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.X86_64.requirements.image.map UInt8.toNat))]
  let rv := Lean.Json.mkObj [
    ("entry", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.RISCV64.requirements.image.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
