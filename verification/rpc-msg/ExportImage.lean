import Models.RpcMsgARM64Entry
import Requirements.HashARM64Equal
import Requirements.HeapAllocARM64Equal
import Requirements.PbNextARM64Equal
import Requirements.ScoreInvalidARM64Equal
import Requirements.TopicFindARM64Equal
import Models.RpcMsgX86_64Entry
import Requirements.HashX86_64Equal
import Requirements.HeapAllocX86_64Equal
import Requirements.PbNextX86_64Equal
import Requirements.ScoreInvalidX86_64Equal
import Requirements.TopicFindX86_64Equal
import Models.RpcMsgRISCV64Entry
import Requirements.HashRISCV64Equal
import Requirements.HeapAllocRISCV64Equal
import Requirements.PbNextRISCV64Equal
import Requirements.ScoreInvalidRISCV64Equal
import Requirements.TopicFindRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("frame", toJson ((Discv5.Baseline.arm64Image RpcMsg.ARM64.words).map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.ARM64.requirements.image.map UInt8.toNat)),
      ("heap_alloc", toJson (Libp2p.HeapAlloc.ARM64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.ARM64.requirements.image.map UInt8.toNat)),
      ("score_invalid", toJson (Libp2p.ScoreInvalid.ARM64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("frame", toJson (RpcMsg.X86_64.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.X86_64.requirements.image.map UInt8.toNat)),
      ("heap_alloc", toJson (Libp2p.HeapAlloc.X86_64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.X86_64.requirements.image.map UInt8.toNat)),
      ("score_invalid", toJson (Libp2p.ScoreInvalid.X86_64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("frame", toJson ((RpcMsg.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.RISCV64.requirements.image.map UInt8.toNat)),
      ("heap_alloc", toJson (Libp2p.HeapAlloc.RISCV64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.RISCV64.requirements.image.map UInt8.toNat)),
      ("score_invalid", toJson (Libp2p.ScoreInvalid.RISCV64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.RISCV64.requirements.image.map UInt8.toNat))])]).compress
