import Lean
import Requirements.MuxRstARM64Equal
import Requirements.MuxRstX86_64Equal
import Requirements.MuxRstRISCV64Equal

open Lean

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj [
    ("arm64", toJson (Libp2p.MuxRst.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.MuxRst.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.MuxRst.RISCV64.requirements.image.map UInt8.toNat))]
