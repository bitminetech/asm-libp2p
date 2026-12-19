import Models.QDialFailedARM64Entry
import Requirements.ActionReserveARM64Equal
import Requirements.AllocSlotARM64Equal
import Requirements.ConnARM64Equal
import Requirements.ConnFreeARM64Equal
import Requirements.ConnTeardownARM64Equal
import Requirements.CopyARM64Equal
import Requirements.DwRingARM64Equal
import Requirements.GossipPeerDownARM64Equal
import Requirements.GossipPeerUpARM64Equal
import Requirements.GSAllocARM64Equal
import Requirements.GsProposalARM64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.MeshRemoveARM64Equal
import Requirements.MsPutARM64Equal
import Requirements.MsProtoPutARM64Equal
import Requirements.PeerDownARM64Equal
import Requirements.PeerOtherARM64Equal
import Requirements.PeerReleaseARM64Equal
import Requirements.PromiseDropPeerARM64Equal
import Requirements.QReasonARM64Equal
import Requirements.ScoreMeshLeaveARM64Equal
import Requirements.SlotARM64Equal
import Requirements.StreamFreeARM64Equal
import Requirements.StreamIndexARM64Equal
import Requirements.StreamKillARM64Equal
import Requirements.StreamMsOutARM64Equal
import Requirements.StreamMsProtoARM64Equal
import Requirements.StreamNewARM64Equal
import Requirements.StreamOpenARM64Equal
import Requirements.StreamProposeARM64Equal
import Requirements.StreamQueueARM64Equal
import Requirements.StreamResetARM64Equal
import Requirements.ZeroARM64Equal
import Models.QDialFailedX86_64Entry
import Requirements.ActionReserveX86_64Equal
import Requirements.AllocSlotX86_64Equal
import Requirements.ConnX86_64Equal
import Requirements.ConnFreeX86_64Equal
import Requirements.ConnTeardownX86_64Equal
import Requirements.CopyX86_64Equal
import Requirements.DwRingX86_64Equal
import Requirements.GossipPeerDownX86_64Equal
import Requirements.GossipPeerUpX86_64Equal
import Requirements.GSAllocX86_64Equal
import Requirements.GsProposalX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Requirements.MsPutX86_64Equal
import Requirements.MsProtoPutX86_64Equal
import Requirements.PeerDownX86_64Equal
import Requirements.PeerOtherX86_64Equal
import Requirements.PeerReleaseX86_64Equal
import Requirements.PromiseDropPeerX86_64Equal
import Requirements.QReasonX86_64Equal
import Requirements.ScoreMeshLeaveX86_64Equal
import Requirements.SlotX86_64Equal
import Requirements.StreamFreeX86_64Equal
import Requirements.StreamIndexX86_64Equal
import Requirements.StreamKillX86_64Equal
import Requirements.StreamMsOutX86_64Equal
import Requirements.StreamMsProtoX86_64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.StreamOpenX86_64Equal
import Requirements.StreamProposeX86_64Equal
import Requirements.StreamQueueX86_64Equal
import Requirements.StreamResetX86_64Equal
import Requirements.ZeroX86_64Equal
import Models.QDialFailedRISCV64Entry
import Requirements.ActionReserveRISCV64Equal
import Requirements.AllocSlotRISCV64Equal
import Requirements.ConnRISCV64Equal
import Requirements.ConnFreeRISCV64Equal
import Requirements.ConnTeardownRISCV64Equal
import Requirements.CopyRISCV64Equal
import Requirements.DecayRISCV64Equal
import Requirements.DwRingRISCV64Equal
import Requirements.GossipPeerDownRISCV64Equal
import Requirements.GossipPeerUpRISCV64Equal
import Requirements.GSAllocRISCV64Equal
import Requirements.GsProposalRISCV64Equal
import Requirements.HeapFreeRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Requirements.MsProtoPutRISCV64Equal
import Requirements.PeerDownRISCV64Equal
import Requirements.PeerOtherRISCV64Equal
import Requirements.PeerReleaseRISCV64Equal
import Requirements.PromiseDropPeerRISCV64Equal
import Requirements.QReasonRISCV64Equal
import Requirements.ScoreMeshLeaveRISCV64Equal
import Requirements.SlotRISCV64Equal
import Requirements.StreamFreeRISCV64Equal
import Requirements.StreamIndexRISCV64Equal
import Requirements.StreamKillRISCV64Equal
import Requirements.StreamMsOutRISCV64Equal
import Requirements.StreamMsProtoRISCV64Equal
import Requirements.StreamNewRISCV64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.StreamProposeRISCV64Equal
import Requirements.StreamQueueRISCV64Equal
import Requirements.StreamResetRISCV64Equal
import Requirements.ZeroRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("dial_failed", toJson ((Discv5.Baseline.arm64Image QDialFailed.ARM64.words).map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.ARM64.requirements.image.map UInt8.toNat)),
      ("alloc_slot", toJson (Libp2p.AllocSlot.ARM64.requirements.image.map UInt8.toNat)),
      ("conn", toJson ((@Libp2p.Conn.ARM64.requirements Libp2p.QDialFailed.ARM64.connectionPlacement).image.map UInt8.toNat)),
      ("conn_free", toJson (Libp2p.ConnFree.ARM64.requirements.image.map UInt8.toNat)),
      ("conn_teardown", toJson (Libp2p.ConnTeardown.ARM64.requirements.image.map UInt8.toNat)),
      ("copy", toJson (Libp2p.Copy.ARM64.requirements.image.map UInt8.toNat)),
      ("dw_ring", toJson (Libp2p.DwRing.ARM64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_down", toJson (Libp2p.GossipPeerDown.ARM64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_up", toJson (Libp2p.GossipPeerUp.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (Libp2p.GSAlloc.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_proposal", toJson (Libp2p.GsProposal.ARM64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.ARM64.requirements.image.map UInt8.toNat)),
      ("ms_put", toJson (Libp2p.MsPut.ARM64.requirements.image.map UInt8.toNat)),
      ("ms_put_proto", toJson (Libp2p.MsProtoPut.ARM64.requirements.image.map UInt8.toNat)),
      ("peer_down", toJson (Libp2p.PeerDown.ARM64.requirements.image.map UInt8.toNat)),
      ("peer_other", toJson (Libp2p.PeerOther.ARM64.requirements.image.map UInt8.toNat)),
      ("peer_release", toJson (Libp2p.PeerRelease.ARM64.requirements.image.map UInt8.toNat)),
      ("promise_drop_peer", toJson (Libp2p.PromiseDropPeer.ARM64.requirements.image.map UInt8.toNat)),
      ("qreason", toJson (Libp2p.QReason.ARM64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.ARM64.requirements.image.map UInt8.toNat)),
      ("slot", toJson (Libp2p.Slot.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_free", toJson (Libp2p.StreamFree.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_index", toJson (Libp2p.StreamIndex.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_kill", toJson (Libp2p.StreamKill.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_ms_out", toJson (Libp2p.StreamMsOut.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_ms_proto", toJson (Libp2p.StreamMsProto.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_new", toJson (Libp2p.StreamNew.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_open", toJson (Libp2p.StreamOpen.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_propose", toJson (Libp2p.StreamPropose.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_queue", toJson (Libp2p.StreamQueue.ARM64.requirements.image.map UInt8.toNat)),
      ("stream_reset", toJson (Libp2p.StreamReset.ARM64.requirements.image.map UInt8.toNat)),
      ("zero", toJson (Libp2p.Zero.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("dial_failed", toJson (QDialFailed.X86_64.image.map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.X86_64.requirements.image.map UInt8.toNat)),
      ("alloc_slot", toJson (Libp2p.AllocSlot.X86_64.requirements.image.map UInt8.toNat)),
      ("conn", toJson ((@Libp2p.Conn.X86_64.requirements Libp2p.QDialFailed.X86_64.connectionPlacement).image.map UInt8.toNat)),
      ("conn_free", toJson (Libp2p.ConnFree.X86_64.requirements.image.map UInt8.toNat)),
      ("conn_teardown", toJson (Libp2p.ConnTeardown.X86_64.requirements.image.map UInt8.toNat)),
      ("copy", toJson (Libp2p.Copy.X86_64.requirements.image.map UInt8.toNat)),
      ("dw_ring", toJson (Libp2p.DwRing.X86_64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_down", toJson (Libp2p.GossipPeerDown.X86_64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_up", toJson (Libp2p.GossipPeerUp.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (Libp2p.GSAlloc.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_proposal", toJson (Libp2p.GsProposal.X86_64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.X86_64.requirements.image.map UInt8.toNat)),
      ("ms_put", toJson (Libp2p.MsPut.X86_64.requirements.image.map UInt8.toNat)),
      ("ms_put_proto", toJson (Libp2p.MsProtoPut.X86_64.requirements.image.map UInt8.toNat)),
      ("peer_down", toJson (Libp2p.PeerDown.X86_64.requirements.image.map UInt8.toNat)),
      ("peer_other", toJson (Libp2p.PeerOther.X86_64.requirements.image.map UInt8.toNat)),
      ("peer_release", toJson (Libp2p.PeerRelease.X86_64.requirements.image.map UInt8.toNat)),
      ("promise_drop_peer", toJson (Libp2p.PromiseDropPeer.X86_64.requirements.image.map UInt8.toNat)),
      ("qreason", toJson (Libp2p.QReason.X86_64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.X86_64.requirements.image.map UInt8.toNat)),
      ("slot", toJson (Libp2p.Slot.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_free", toJson (Libp2p.StreamFree.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_index", toJson (Libp2p.StreamIndex.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_kill", toJson (Libp2p.StreamKill.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_ms_out", toJson (Libp2p.StreamMsOut.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_ms_proto", toJson (Libp2p.StreamMsProto.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_new", toJson (Libp2p.StreamNew.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_open", toJson (Libp2p.StreamOpen.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_propose", toJson (Libp2p.StreamPropose.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_queue", toJson (Libp2p.StreamQueue.X86_64.requirements.image.map UInt8.toNat)),
      ("stream_reset", toJson (Libp2p.StreamReset.X86_64.requirements.image.map UInt8.toNat)),
      ("zero", toJson (Libp2p.Zero.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("dial_failed", toJson ((QDialFailed.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("action", toJson (Libp2p.ActionReserve.RISCV64.requirements.image.map UInt8.toNat)),
      ("alloc_slot", toJson (Libp2p.AllocSlot.RISCV64.requirements.image.map UInt8.toNat)),
      ("conn", toJson ((@Libp2p.Conn.RISCV64.requirements Libp2p.QDialFailed.RISCV64.connectionPlacement).image.map UInt8.toNat)),
      ("conn_free", toJson (Libp2p.ConnFree.RISCV64.requirements.image.map UInt8.toNat)),
      ("conn_teardown", toJson (Libp2p.ConnTeardown.RISCV64.requirements.image.map UInt8.toNat)),
      ("copy", toJson (Libp2p.Copy.RISCV64.requirements.image.map UInt8.toNat)),
      ("decay", toJson (Libp2p.Decay.RISCV64.requirements.image.map UInt8.toNat)),
      ("dw_ring", toJson (Libp2p.DwRing.RISCV64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_down", toJson (Libp2p.GossipPeerDown.RISCV64.requirements.image.map UInt8.toNat)),
      ("gossip_peer_up", toJson (Libp2p.GossipPeerUp.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (Libp2p.GSAlloc.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_proposal", toJson (Libp2p.GsProposal.RISCV64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (Libp2p.MeshRemove.RISCV64.requirements.image.map UInt8.toNat)),
      ("ms_put", toJson (Libp2p.MsPut.RISCV64.requirements.image.map UInt8.toNat)),
      ("ms_put_proto", toJson (Libp2p.MsProtoPut.RISCV64.requirements.image.map UInt8.toNat)),
      ("peer_down", toJson (Libp2p.PeerDown.RISCV64.requirements.image.map UInt8.toNat)),
      ("peer_other", toJson (Libp2p.PeerOther.RISCV64.requirements.image.map UInt8.toNat)),
      ("peer_release", toJson (Libp2p.PeerRelease.RISCV64.requirements.image.map UInt8.toNat)),
      ("promise_drop_peer", toJson (Libp2p.PromiseDropPeer.RISCV64.requirements.image.map UInt8.toNat)),
      ("qreason", toJson (Libp2p.QReason.RISCV64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (Libp2p.ScoreMeshLeave.RISCV64.requirements.image.map UInt8.toNat)),
      ("slot", toJson (Libp2p.Slot.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_free", toJson (Libp2p.StreamFree.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_index", toJson (Libp2p.StreamIndex.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_kill", toJson (Libp2p.StreamKill.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_ms_out", toJson (Libp2p.StreamMsOut.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_ms_proto", toJson (Libp2p.StreamMsProto.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_new", toJson (Libp2p.StreamNew.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_open", toJson (Libp2p.StreamOpen.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_propose", toJson (Libp2p.StreamPropose.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_queue", toJson (Libp2p.StreamQueue.RISCV64.requirements.image.map UInt8.toNat)),
      ("stream_reset", toJson (Libp2p.StreamReset.RISCV64.requirements.image.map UInt8.toNat)),
      ("zero", toJson (Libp2p.Zero.RISCV64.requirements.image.map UInt8.toNat))])]).compress
