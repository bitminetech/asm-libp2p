import Requirements.GossipOutReadyARM64Equal
import Requirements.GossipOutReadyX86_64Equal
import Requirements.GossipOutReadyRISCV64Equal
import Lean.Data.Json

open Libp2p.GossipOutReady Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("ext-arm64", toJson (Libp2p.GSSendExt.ARM64.requirements.image.map UInt8.toNat)),
    ("ext-x86_64", toJson (Libp2p.GSSendExt.X86_64.requirements.image.map UInt8.toNat)),
    ("ext-riscv64", toJson (Libp2p.GSSendExt.RISCV64.requirements.image.map UInt8.toNat)),
    ("send-arm64", toJson (Libp2p.GSSendSub.ARM64.requirements.image.map UInt8.toNat)),
    ("send-x86_64", toJson (Libp2p.GSSendSub.X86_64.requirements.image.map UInt8.toNat)),
    ("send-riscv64", toJson (Libp2p.GSSendSub.RISCV64.requirements.image.map UInt8.toNat))]).compress
