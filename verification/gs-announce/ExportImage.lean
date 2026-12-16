import Requirements.GSAnnounceARM64Equal
import Requirements.GSAnnounceX86_64Equal
import Requirements.GSAnnounceRISCV64Equal
import Lean.Data.Json

open Libp2p.GSAnnounce Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("ready-arm64", toJson (Libp2p.GsReady.ARM64.requirements.image.map UInt8.toNat)),
    ("ready-x86_64", toJson (Libp2p.GsReady.X86_64.requirements.image.map UInt8.toNat)),
    ("ready-riscv64", toJson (Libp2p.GsReady.RISCV64.requirements.image.map UInt8.toNat)),
    ("send-arm64", toJson (Libp2p.GSSendSub.ARM64.requirements.image.map UInt8.toNat)),
    ("send-x86_64", toJson (Libp2p.GSSendSub.X86_64.requirements.image.map UInt8.toNat)),
    ("send-riscv64", toJson (Libp2p.GSSendSub.RISCV64.requirements.image.map UInt8.toNat))]).compress
