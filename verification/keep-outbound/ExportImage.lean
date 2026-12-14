import Models.KeepOutboundARM64
import Models.KeepOutboundX86_64
import Models.KeepOutboundRISCV64
import Requirements.ListOutboundARM64Equal
import Requirements.ListOutboundX86_64Equal
import Requirements.ListOutboundRISCV64Equal
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Libp2p.KeepOutbound.ARM64.words.flatMap Arm64.Program.wordToBytesLE).map BitVec.toNat,
      Libp2p.ListOutbound.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.KeepOutbound.X86_64.image.map UInt8.toNat,
      Libp2p.ListOutbound.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.KeepOutbound.RISCV64.image.map BitVec.toNat,
      Libp2p.ListOutbound.RISCV64.requirements.image.map UInt8.toNat))
  ]).compress
