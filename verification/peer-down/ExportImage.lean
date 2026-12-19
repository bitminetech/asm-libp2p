import Requirements.GossipPeerDownARM64Equal
import Requirements.GossipPeerDownX86_64Equal
import Requirements.GossipPeerDownRISCV64Equal
import Requirements.ActionReserveARM64Equal
import Requirements.ActionReserveX86_64Equal
import Requirements.ActionReserveRISCV64Equal
import Requirements.CopyARM64Equal
import Requirements.CopyX86_64Equal
import Requirements.CopyRISCV64Equal
import Requirements.PeerReleaseARM64Equal
import Requirements.PeerReleaseX86_64Equal
import Requirements.PeerReleaseRISCV64Equal
import Requirements.MeshRemoveARM64Equal
import Requirements.MeshRemoveX86_64Equal
import Requirements.MeshRemoveRISCV64Equal
import Requirements.PromiseDropPeerARM64Equal
import Requirements.PromiseDropPeerX86_64Equal
import Requirements.PromiseDropPeerRISCV64Equal
import Requirements.PeerDownARM64Equal
import Requirements.PeerDownX86_64Equal
import Requirements.PeerDownRISCV64Equal
import Lean.Data.Json

open Libp2p.PeerDown Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("gossip-arm64", toJson (Libp2p.GossipPeerDown.ARM64.requirements.image.map UInt8.toNat)),
    ("gossip-x86_64", toJson (Libp2p.GossipPeerDown.X86_64.requirements.image.map UInt8.toNat)),
    ("gossip-riscv64", toJson (Libp2p.GossipPeerDown.RISCV64.requirements.image.map UInt8.toNat)),
    ("action-arm64", toJson (Libp2p.ActionReserve.ARM64.requirements.image.map UInt8.toNat)),
    ("action-x86_64", toJson (Libp2p.ActionReserve.X86_64.requirements.image.map UInt8.toNat)),
    ("action-riscv64", toJson (Libp2p.ActionReserve.RISCV64.requirements.image.map UInt8.toNat)),
    ("copy-arm64", toJson (Libp2p.Copy.ARM64.requirements.image.map UInt8.toNat)),
    ("copy-x86_64", toJson (Libp2p.Copy.X86_64.requirements.image.map UInt8.toNat)),
    ("copy-riscv64", toJson (Libp2p.Copy.RISCV64.requirements.image.map UInt8.toNat)),
    ("release-arm64", toJson (Libp2p.PeerRelease.ARM64.requirements.image.map UInt8.toNat)),
    ("release-x86_64", toJson (Libp2p.PeerRelease.X86_64.requirements.image.map UInt8.toNat)),
    ("release-riscv64", toJson (Libp2p.PeerRelease.RISCV64.requirements.image.map UInt8.toNat)),
    ("drop-arm64", toJson (Libp2p.PromiseDropPeer.ARM64.requirements.image.map UInt8.toNat)),
    ("drop-x86_64", toJson (Libp2p.PromiseDropPeer.X86_64.requirements.image.map UInt8.toNat)),
    ("drop-riscv64", toJson (Libp2p.PromiseDropPeer.RISCV64.requirements.image.map UInt8.toNat)),
    ("remove-arm64", toJson (Libp2p.MeshRemove.ARM64.requirements.image.map UInt8.toNat)),
    ("remove-x86_64", toJson (Libp2p.MeshRemove.X86_64.requirements.image.map UInt8.toNat)),
    ("remove-riscv64", toJson (Libp2p.MeshRemove.RISCV64.requirements.image.map UInt8.toNat)),
    ("leave-arm64", toJson (Libp2p.ScoreMeshLeave.ARM64.requirements.image.map UInt8.toNat)),
    ("leave-x86_64", toJson (Libp2p.ScoreMeshLeave.X86_64.requirements.image.map UInt8.toNat)),
    ("leave-riscv64", toJson (Libp2p.ScoreMeshLeave.RISCV64.requirements.image.map UInt8.toNat)),
    ("square-riscv64", toJson (Libp2p.Decay.RISCV64.requirements.image.map UInt8.toNat))]).compress
