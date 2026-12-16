import Requirements.SeenExpireARM64Equal
import Requirements.SeenExpireX86_64Equal
import Requirements.SeenExpireRISCV64Equal
import Lean.Data.Json

open Libp2p.SeenExpire Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("tail-arm64", toJson (Libp2p.SeenDropTail.ARM64.requirements.image.map UInt8.toNat)),
    ("tail-x86_64", toJson (Libp2p.SeenDropTail.X86_64.requirements.image.map UInt8.toNat)),
    ("tail-riscv64", toJson (Libp2p.SeenDropTail.RISCV64.requirements.image.map UInt8.toNat))]).compress
