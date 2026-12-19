import Models.FanoutMaintainRISCV64
import Requirements.CandidatesRISCV64Equal
import Models.FanoutMaintainX86_64
import Requirements.CandidatesX86_64Equal
import Models.FanoutMaintainARM64
import Requirements.CandidatesARM64Equal
import Models.ShuffleRISCV64
import Models.ShuffleX86_64
import Models.ShuffleARM64
import Models.RandomBelowRISCV64
import Models.RandomBelowX86_64
import Models.RandomBelowARM64
import Models.RandomBlockARM64
import Models.RandomBlockX86_64
import Models.RandomBlockRISCV64
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("fanout", toJson ((Discv5.Baseline.arm64Image FanoutMaintain.ARM64.words).map UInt8.toNat)),
      ("candidates", toJson (Candidates.ARM64.requirements.image.map UInt8.toNat)),
      ("shuffle", toJson ((Shuffle.ARM64.image Shuffle.ARM64.linux).map UInt8.toNat)),
      ("below", toJson ((Shuffle.ARM64.draw 0 Shuffle.ARM64.linux).toNat)),
      ("outer", toJson ((RandomBelow.ARM64.image RandomBelow.ARM64.linux).map UInt8.toNat)),
      ("draw", toJson ((RandomBelow.ARM64.draw 0 RandomBelow.ARM64.linux).toNat)),
      ("wrapper", toJson ((RandomBlock.ARM64.image RandomBlock.ARM64.linux).map UInt8.toNat)),
      ("callee", toJson (RandomBlock.ARM64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((RandomBlock.ARM64.sha 0 RandomBlock.ARM64.linux).toNat))]),
    ("x86_64", Json.mkObj [
      ("fanout", toJson (FanoutMaintain.X86_64.image.map UInt8.toNat)),
      ("candidates", toJson (Candidates.X86_64.requirements.image.map UInt8.toNat)),
      ("shuffle", toJson ((Shuffle.X86_64.image Shuffle.X86_64.linux).map UInt8.toNat)),
      ("below", toJson ((Shuffle.X86_64.draw 0 Shuffle.X86_64.linux).toNat)),
      ("outer", toJson ((RandomBelow.X86_64.image RandomBelow.X86_64.linux).map UInt8.toNat)),
      ("draw", toJson ((RandomBelow.X86_64.draw 0 RandomBelow.X86_64.linux).toNat)),
      ("wrapper", toJson ((RandomBlock.X86_64.image RandomBlock.X86_64.linux).map UInt8.toNat)),
      ("callee", toJson (RandomBlock.X86_64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((RandomBlock.X86_64.sha 0 RandomBlock.X86_64.linux).toNat))]),
    ("riscv64", Json.mkObj [
      ("fanout", toJson ((FanoutMaintain.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("candidates", toJson (Candidates.RISCV64.requirements.image.map UInt8.toNat)),
      ("shuffle", toJson ((Shuffle.RISCV64.image Shuffle.RISCV64.linux).map UInt8.toNat)),
      ("below", toJson ((Shuffle.RISCV64.draw 0 Shuffle.RISCV64.linux).toNat)),
      ("outer", toJson ((RandomBelow.RISCV64.image RandomBelow.RISCV64.linux).map UInt8.toNat)),
      ("draw", toJson ((RandomBelow.RISCV64.draw 0 RandomBelow.RISCV64.linux).toNat)),
      ("wrapper", toJson ((RandomBlock.RISCV64.image RandomBlock.RISCV64.linux).map UInt8.toNat)),
      ("callee", toJson (RandomBlock.RISCV64.calleeImage.map UInt8.toNat)),
      ("delta", toJson ((RandomBlock.RISCV64.sha 0 RandomBlock.RISCV64.linux).toNat))])]).compress
