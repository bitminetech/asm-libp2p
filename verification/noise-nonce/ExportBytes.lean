import Requirements.NoiseNonceARM64Equal
import Requirements.NoiseNonceX86_64Equal
import Requirements.NoiseNonceRISCV64Equal
import Lean.Data.Json.FromToJson.Basic

open Lean

def main : IO Unit := do
  let arm64 := Libp2p.NoiseNonce.ARM64.requirements.image.map UInt8.toNat
  let x86_64 := Libp2p.NoiseNonce.X86_64.requirements.image.map UInt8.toNat
  let riscv64 := Libp2p.NoiseNonce.RISCV64.requirements.image.map UInt8.toNat
  IO.println <| (Json.mkObj [("arm64", toJson arm64), ("x86_64", toJson x86_64),
    ("riscv64", toJson riscv64)]).compress
