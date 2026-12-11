import Requirements.TopicAtARM64Equal
import Requirements.TopicAtX86_64Equal
import Requirements.TopicAtRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.TopicAt.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.TopicAt.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.TopicAt.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
