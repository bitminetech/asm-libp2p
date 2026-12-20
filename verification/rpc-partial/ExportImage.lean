import Models.RpcPartialARM64Entry
import Requirements.ActionReserveARM64Equal
import Requirements.HashARM64Equal
import Requirements.PbNextARM64Equal
import Requirements.TopicFindARM64Equal
import Models.RpcPartialX86_64Entry
import Requirements.ActionReserveX86_64Equal
import Requirements.HashX86_64Equal
import Requirements.PbNextX86_64Equal
import Requirements.TopicFindX86_64Equal
import Models.RpcPartialRISCV64Entry
import Requirements.ActionReserveRISCV64Equal
import Requirements.HashRISCV64Equal
import Requirements.PbNextRISCV64Equal
import Requirements.TopicFindRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("frame", toJson ((Discv5.Baseline.arm64Image RpcPartial.ARM64.words).map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.ARM64.requirements.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.ARM64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.ARM64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("frame", toJson (RpcPartial.X86_64.image.map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.X86_64.requirements.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.X86_64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.X86_64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("frame", toJson ((RpcPartial.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.RISCV64.requirements.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.RISCV64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.RISCV64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.RISCV64.requirements.image.map UInt8.toNat))])]).compress
