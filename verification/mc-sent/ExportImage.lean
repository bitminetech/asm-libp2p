import Models.McSentARM64
import Models.McSentX86_64
import Models.McSentRISCV64
import Models.TopicAtARM64
import Models.TopicAtX86_64
import Models.TopicAtRISCV64
import Models.PeerAtARM64
import Models.PeerAtX86_64
import Models.PeerAtRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.McSent.ARM64.words).map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.McSent.X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.McSent.RISCV64.image.map BitVec.toNat)),
    ("topic_at-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.TopicAt.ARM64.words).map UInt8.toNat)),
    ("topic_at-x86_64", toJson (Libp2p.TopicAt.X86_64.image.map UInt8.toNat)),
    ("topic_at-riscv64", toJson (Libp2p.TopicAt.RISCV64.image.map BitVec.toNat)),
    ("peer_at-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.PeerAt.ARM64.words).map UInt8.toNat)),
    ("peer_at-x86_64", toJson (Libp2p.PeerAt.X86_64.image.map UInt8.toNat)),
    ("peer_at-riscv64", toJson (Libp2p.PeerAt.RISCV64.image.map BitVec.toNat))
  ]).compress
