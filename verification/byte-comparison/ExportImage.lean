import Lean
import Requirements.ByteComparisonARM64Equal
import Requirements.ByteComparisonX86_64Equal
import Requirements.ByteComparisonRISCV64Equal

open Lean Libp2p.ByteComparison

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat))]
