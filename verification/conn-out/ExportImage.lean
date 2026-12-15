import Requirements.ConnOutARM64Equal
import Requirements.ConnOutX86_64Equal
import Requirements.ConnOutRISCV64Equal
import Lean.Data.Json

open Libp2p.ConnOut Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("ms-arm64", toJson (Libp2p.MsPut.ARM64.requirements.image.map UInt8.toNat)),
    ("ms-x86_64", toJson (Libp2p.MsPut.X86_64.requirements.image.map UInt8.toNat)),
    ("ms-riscv64", toJson (Libp2p.MsPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("noise-arm64", toJson (Libp2p.NoiseOut.ARM64.requirements.image.map UInt8.toNat)),
    ("noise-x86_64", toJson (Libp2p.NoiseOut.X86_64.requirements.image.map UInt8.toNat)),
    ("noise-riscv64", toJson (Libp2p.NoiseOut.RISCV64.requirements.image.map UInt8.toNat))]).compress
