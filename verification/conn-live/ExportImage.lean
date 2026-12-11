import Requirements.ConnLiveARM64Equal
import Requirements.ConnLiveX86_64Equal
import Requirements.ConnLiveRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.ConnLive.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.ConnLive.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.ConnLive.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
