import Requirements.GSSendPartialARM64Equal
import Requirements.GSSendPartialX86_64Equal
import Requirements.GSSendPartialRISCV64Equal
import Lean.Data.Json

open Libp2p.GSSendPartial Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("rpc-arm64", toJson (Libp2p.GSRpc.ARM64.requirements.image.map UInt8.toNat)),
    ("rpc-x86_64", toJson (Libp2p.GSRpc.X86_64.requirements.image.map UInt8.toNat)),
    ("rpc-riscv64", toJson (Libp2p.GSRpc.RISCV64.requirements.image.map UInt8.toNat)),
    ("push-arm64", toJson (Libp2p.GSPush.ARM64.requirements.image.map UInt8.toNat)),
    ("push-x86_64", toJson (Libp2p.GSPush.X86_64.requirements.image.map UInt8.toNat)),
    ("push-riscv64", toJson (Libp2p.GSPush.RISCV64.requirements.image.map UInt8.toNat))]).compress
