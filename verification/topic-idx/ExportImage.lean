import Requirements.TopicIdxARM64Equal
import Requirements.TopicIdxX86_64Equal
import Requirements.TopicIdxRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.TopicIdx.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.TopicIdx.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.TopicIdx.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
