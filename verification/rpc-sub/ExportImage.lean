import Models.RpcSubARM64Entry
import Requirements.HashARM64Equal
import Requirements.MeshRemoveARM64Equal
import Requirements.PbNextARM64Equal
import Requirements.PeerTopicARM64Equal
import Requirements.ScoreMeshLeaveARM64Equal
import Requirements.TopicFindARM64Equal
import Models.RpcSubX86_64Entry
import Requirements.HashX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Requirements.PbNextX86_64Equal
import Requirements.PeerTopicX86_64Equal
import Requirements.ScoreMeshLeaveX86_64Equal
import Requirements.TopicFindX86_64Equal
import Models.RpcSubRISCV64Entry
import Requirements.DecayRISCV64Equal
import Requirements.HashRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Requirements.PbNextRISCV64Equal
import Requirements.PeerTopicRISCV64Equal
import Requirements.ScoreMeshLeaveRISCV64Equal
import Requirements.TopicFindRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("frame", toJson ((Discv5.Baseline.arm64Image RpcSub.ARM64.words).map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.ARM64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.ARM64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.ARM64.requirements.image.map UInt8.toNat)),
      ("peer_topic", toJson (Libp2p.PeerTopic.ARM64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.ARM64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("frame", toJson (RpcSub.X86_64.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.X86_64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.X86_64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.X86_64.requirements.image.map UInt8.toNat)),
      ("peer_topic", toJson (Libp2p.PeerTopic.X86_64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.X86_64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("frame", toJson ((RpcSub.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("decay", toJson (Libp2p.Decay.RISCV64.requirements.image.map UInt8.toNat)),
      ("hash", toJson (Libp2p.Hash.RISCV64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.RISCV64.requirements.image.map UInt8.toNat)),
      ("pb_next", toJson (Libp2p.PbNext.RISCV64.requirements.image.map UInt8.toNat)),
      ("peer_topic", toJson (Libp2p.PeerTopic.RISCV64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.RISCV64.requirements.image.map UInt8.toNat)),
      ("topic_find", toJson (Libp2p.TopicFind.RISCV64.requirements.image.map UInt8.toNat))])]).compress
