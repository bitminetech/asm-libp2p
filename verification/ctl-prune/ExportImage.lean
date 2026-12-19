import Models.CtlPruneARM64
import Requirements.PbNextARM64Equal
import Requirements.MeshRemoveARM64Equal
import Models.CtlPruneX86_64
import Requirements.PbNextX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Models.CtlPruneRISCV64
import Requirements.PbNextRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("prune", toJson ((Discv5.Baseline.arm64Image CtlPrune.ARM64.words).map UInt8.toNat)),
      ("field", toJson (PbNext.ARM64.requirements.image.map UInt8.toNat)),
      ("remove", toJson (MeshRemove.ARM64.requirements.image.map UInt8.toNat)),
      ("leave", toJson (ScoreMeshLeave.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("prune", toJson (CtlPrune.X86_64.image.map UInt8.toNat)),
      ("field", toJson (PbNext.X86_64.requirements.image.map UInt8.toNat)),
      ("remove", toJson (MeshRemove.X86_64.requirements.image.map UInt8.toNat)),
      ("leave", toJson (ScoreMeshLeave.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("prune", toJson ((CtlPrune.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("field", toJson (PbNext.RISCV64.requirements.image.map UInt8.toNat)),
      ("remove", toJson (MeshRemove.RISCV64.requirements.image.map UInt8.toNat)),
      ("leave", toJson (ScoreMeshLeave.RISCV64.requirements.image.map UInt8.toNat)),
      ("square", toJson (Decay.RISCV64.requirements.image.map UInt8.toNat))])]).compress
