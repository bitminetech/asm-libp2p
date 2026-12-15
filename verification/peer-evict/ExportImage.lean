import Requirements.PeerEvictARM64Equal
import Requirements.PeerEvictX86_64Equal
import Requirements.PeerEvictRISCV64Equal
import Lean.Data.Json

open Libp2p.PeerEvict Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("release-arm64", toJson (Libp2p.PeerRelease.ARM64.requirements.image.map UInt8.toNat)),
    ("release-x86_64", toJson (Libp2p.PeerRelease.X86_64.requirements.image.map UInt8.toNat)),
    ("release-riscv64", toJson (Libp2p.PeerRelease.RISCV64.requirements.image.map UInt8.toNat))]).compress
