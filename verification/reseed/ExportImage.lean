import Requirements.ReseedARM64Equal
import Requirements.ReseedX86_64Equal
import Requirements.ReseedRISCV64Equal
import Lean.Data.Json

open Libp2p.Reseed Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("wrapper", toJson (ARM64.requirements.image.map UInt8.toNat)),
      ("callee", toJson (ARM64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((ARM64.sha 0 ARM64.linux).toNat))]),
    ("x86_64", Json.mkObj [
      ("wrapper", toJson (X86_64.requirements.image.map UInt8.toNat)),
      ("callee", toJson (X86_64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((X86_64.sha 0 X86_64.linux).toNat))]),
    ("riscv64", Json.mkObj [
      ("wrapper", toJson (RISCV64.requirements.image.map UInt8.toNat)),
      ("callee", toJson (RISCV64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((RISCV64.sha 0 RISCV64.linux).toNat))])]).compress
