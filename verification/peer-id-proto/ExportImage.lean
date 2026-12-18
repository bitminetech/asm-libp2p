import Models.PeerIdProtoARM64
import Models.PeerIdProtoX86_64
import Models.PeerIdProtoRISCV64
import Lean.Data.Json

open Libp2p.PeerIdProto Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("wrapper", toJson ((ARM64.image ARM64.linux).map UInt8.toNat)),
      ("callee", toJson (ARM64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((ARM64.sha 0 ARM64.linux).toNat))]),
    ("x86_64", Json.mkObj [
      ("wrapper", toJson ((X86_64.image X86_64.linux).map UInt8.toNat)),
      ("callee", toJson (X86_64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((X86_64.sha 0 X86_64.linux).toNat))]),
    ("riscv64", Json.mkObj [
      ("wrapper", toJson ((RISCV64.image RISCV64.linux).map UInt8.toNat)),
      ("callee", toJson (RISCV64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((RISCV64.sha 0 RISCV64.linux).toNat))])]).compress
