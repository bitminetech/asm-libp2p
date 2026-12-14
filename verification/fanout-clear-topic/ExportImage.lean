import Models.FanoutClearTopicARM64
import Models.FanoutClearTopicX86_64
import Models.FanoutClearTopicRISCV64
import Models.PeerTopicAtARM64
import Models.PeerTopicAtX86_64
import Models.PeerTopicAtRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

private def image (body peerTopic : List Nat) : Json :=
  Json.mkObj [("body", toJson body), ("peer_topic", toJson peerTopic)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image
      ((Discv5.Baseline.arm64Image Libp2p.FanoutClearTopic.ARM64.words).map UInt8.toNat)
      ((Discv5.Baseline.arm64Image Libp2p.PeerTopicAt.ARM64.words).map UInt8.toNat)),
    ("x86_64", image
      (Libp2p.FanoutClearTopic.X86_64.image.map UInt8.toNat)
      (Libp2p.PeerTopicAt.X86_64.image.map UInt8.toNat)),
    ("riscv64", image
      (Libp2p.FanoutClearTopic.RISCV64.image.map BitVec.toNat)
      (Libp2p.PeerTopicAt.RISCV64.image.map BitVec.toNat))
  ]).compress
