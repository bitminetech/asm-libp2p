import Requirements.PeerTopicAtARM64Equal
import Requirements.PeerTopicAtX86_64Equal
import Requirements.PeerTopicAtRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.PeerTopicAt.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.PeerTopicAt.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.PeerTopicAt.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
