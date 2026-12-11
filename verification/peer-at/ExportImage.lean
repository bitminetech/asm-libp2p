import Requirements.PeerAtARM64Equal
import Requirements.PeerAtX86_64Equal
import Requirements.PeerAtRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.PeerAt.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.PeerAt.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.PeerAt.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
