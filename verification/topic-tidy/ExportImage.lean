import Requirements.TopicTidyARM64Equal
import Requirements.TopicTidyX86_64Equal
import Requirements.TopicTidyRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.TopicTidy.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.TopicTidy.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.TopicTidy.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
