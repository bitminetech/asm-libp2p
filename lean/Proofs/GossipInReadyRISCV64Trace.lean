import Proofs.GossipInReadyRISCV64Finish
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.GossipInReady.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


variable {d : Call}

theorem traceAgreement (h : PublicAgreement c d) : fullTrace c = fullTrace d := by
  obtain ⟨base,stack,state,query,stream,peer,_⟩ := h
  have slots : c.slot = d.slot := by funext k; simp only [Call.slot,Call.frameBase,stack]
  have wrap : wrapperEvent c = wrapperEvent d := by
    funext i
    simp only [wrapperEvent,Call.streamField,Input.inboundAddress,Input.flagsAddress,
      base,slots,state,query,stream,peer]
  have streamEq : StreamIndex.RISCV64.trace c.streamCall = StreamIndex.RISCV64.trace d.streamCall := by
    unfold StreamIndex.RISCV64.trace
    apply List.map_congr_left
    intro i _
    simp only [StreamIndex.RISCV64.expectedEvent,StreamIndex.RISCV64.Call.tableField,
      Call.streamCall,slots,base,state,query]
  have peerEq : PeerAt.RISCV64.trace c.peerCall = PeerAt.RISCV64.trace d.peerCall := by
    unfold PeerAt.RISCV64.trace
    apply List.map_congr_left
    intro i _
    simp only [PeerAt.RISCV64.expectedEvent,PeerAt.RISCV64.Call.tableField,
      Call.peerCall,slots,base,state]
  unfold fullTrace
  rw [wrap,streamEq,peerEq,base]

end Libp2p.GossipInReady.RISCV64
