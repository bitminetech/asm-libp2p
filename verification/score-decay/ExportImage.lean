import Requirements.ScoreDecayARM64Equal
import Requirements.ScoreDecayX86_64Equal
import Requirements.ScoreDecayRISCV64Equal
import Requirements.DecayARM64Equal
import Requirements.DecayX86_64Equal
import Requirements.DecayRISCV64Equal
import Lean.Data.Json

open Libp2p.ScoreDecay Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("decay-arm64", toJson (Libp2p.Decay.ARM64.requirements.image.map UInt8.toNat)),
    ("decay-x86_64", toJson (Libp2p.Decay.X86_64.requirements.image.map UInt8.toNat)),
    ("decay-riscv64", toJson (Libp2p.Decay.RISCV64.requirements.image.map UInt8.toNat))]).compress
