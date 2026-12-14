import Models.GossipInReadyARM64
import Models.GossipInReadyX86_64
import Models.GossipInReadyRISCV64
import Models.StreamIndexARM64
import Models.PeerAtARM64
import Models.StreamIndexX86_64
import Models.PeerAtX86_64
import Models.StreamIndexRISCV64
import Models.PeerAtRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

private def image (body stream peer : List Nat) : Json :=
  Json.mkObj [("body", toJson body), ("stream", toJson stream), ("peer", toJson peer)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image
      ((Discv5.Baseline.arm64Image Libp2p.GossipInReady.ARM64.words).map UInt8.toNat)
      ((Discv5.Baseline.arm64Image Libp2p.StreamIndex.ARM64.words).map UInt8.toNat)
      ((Discv5.Baseline.arm64Image Libp2p.PeerAt.ARM64.words).map UInt8.toNat)),
    ("x86_64", image
      (Libp2p.GossipInReady.X86_64.image.map UInt8.toNat)
      (Libp2p.StreamIndex.X86_64.image.map UInt8.toNat)
      (Libp2p.PeerAt.X86_64.image.map UInt8.toNat)),
    ("riscv64", image
      (Libp2p.GossipInReady.RISCV64.image.map BitVec.toNat)
      (Libp2p.StreamIndex.RISCV64.image.map BitVec.toNat)
      (Libp2p.PeerAt.RISCV64.image.map BitVec.toNat))
  ]).compress
