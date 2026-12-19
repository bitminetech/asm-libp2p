import Models.OnUnsubscribeARM64
import Requirements.PruneToARM64Equal
import Requirements.GSAnnounceARM64Equal
import Requirements.MeshRemoveARM64Equal
import Models.OnUnsubscribeX86_64
import Requirements.PruneToX86_64Equal
import Requirements.GSAnnounceX86_64Equal
import Requirements.MeshRemoveX86_64Equal
import Models.OnUnsubscribeRISCV64
import Requirements.PruneToRISCV64Equal
import Requirements.GSAnnounceRISCV64Equal
import Requirements.MeshRemoveRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("unsubscribe", toJson ((Discv5.Baseline.arm64Image OnUnsubscribe.ARM64.words).map UInt8.toNat)),
      ("prune_to", toJson (PruneTo.ARM64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (MeshRemove.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_announce", toJson (GSAnnounce.ARM64.requirements.image.map UInt8.toNat)),
      ("backoff_secs", toJson (BackoffSecs.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_send_prune", toJson (GSSendPrune.ARM64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (ScoreMeshLeave.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_ready", toJson (GsReady.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_send_sub", toJson (GSSendSub.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_rpc", toJson (GSRpc.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_push", toJson (GSPush.ARM64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (GSAlloc.ARM64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (HeapFree.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("unsubscribe", toJson (OnUnsubscribe.X86_64.image.map UInt8.toNat)),
      ("prune_to", toJson (PruneTo.X86_64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (MeshRemove.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_announce", toJson (GSAnnounce.X86_64.requirements.image.map UInt8.toNat)),
      ("backoff_secs", toJson (BackoffSecs.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_send_prune", toJson (GSSendPrune.X86_64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (ScoreMeshLeave.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_ready", toJson (GsReady.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_send_sub", toJson (GSSendSub.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_rpc", toJson (GSRpc.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_push", toJson (GSPush.X86_64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (GSAlloc.X86_64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (HeapFree.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("unsubscribe", toJson ((OnUnsubscribe.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("prune_to", toJson (PruneTo.RISCV64.requirements.image.map UInt8.toNat)),
      ("mesh_remove", toJson (MeshRemove.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_announce", toJson (GSAnnounce.RISCV64.requirements.image.map UInt8.toNat)),
      ("backoff_secs", toJson (BackoffSecs.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_send_prune", toJson (GSSendPrune.RISCV64.requirements.image.map UInt8.toNat)),
      ("score_mesh_leave", toJson (ScoreMeshLeave.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_ready", toJson (GsReady.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_send_sub", toJson (GSSendSub.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_rpc", toJson (GSRpc.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_push", toJson (GSPush.RISCV64.requirements.image.map UInt8.toNat)),
      ("decay", toJson (Decay.RISCV64.requirements.image.map UInt8.toNat)),
      ("gs_alloc", toJson (GSAlloc.RISCV64.requirements.image.map UInt8.toNat)),
      ("heap_free", toJson (HeapFree.RISCV64.requirements.image.map UInt8.toNat))])]).compress
