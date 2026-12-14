import Proofs.FanoutClearTopicRISCV64Finish
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


variable {d : Call}

theorem sameWrapper (h : PublicAgreement c d) (i : Fin 39)
    (row : i.val = 21 ∨ i.val = 25 → c.request.flagsAddress n = d.request.flagsAddress n) :
    wrapperEvent c n i = wrapperEvent d n i := by
  obtain ⟨base,stack,state,query,_,count,_⟩ := h
  have slots : c.slot = d.slot := by funext k; simp only [Call.slot,Call.frameBase,stack]
  simp only [wrapperEvent,base,slots,state,query,count]
  split <;> first | rfl | rw [row (by omega)]

theorem sameLeaf (h : PublicAgreement c d) :
    (PeerTopicAt.RISCV64.trace c.peerTopic).map (leafEvent c) =
    (PeerTopicAt.RISCV64.trace d.peerTopic).map (leafEvent d) := by
  obtain ⟨base,stack,state,_⟩ := h
  have event : leafEvent c = leafEvent d := by funext o; simp only [leafEvent,base]
  rw [event]
  apply congrArg (List.map (leafEvent d))
  unfold PeerTopicAt.RISCV64.trace
  apply List.map_congr_left
  intro i _
  simp only [PeerTopicAt.RISCV64.expectedEvent,PeerTopicAt.RISCV64.Call.topicCountAddress,
    PeerTopicAt.RISCV64.Call.tableField,Call.peerTopic,Call.slot,Call.frameBase,base,stack,state]

theorem sameIteration (h : PublicAgreement c d) (small : n < c.request.peers) :
    iteration c n = iteration d n := by
  obtain ⟨flags,memberEq⟩ := h.2.2.2.2.2.2 n small
  have wrap : wrapperEvent c n = wrapperEvent d n :=
    funext (fun i => sameWrapper h i (fun _ => flags))
  unfold iteration
  rw [wrap, memberEq, sameLeaf h]

theorem traceAgreement (h : PublicAgreement c d) : fullTrace c = fullTrace d := by
  have fixed (xs : List (Fin 39)) (away : ∀ i ∈ xs, ¬ (i.val = 21 ∨ i.val = 25)) :
      xs.map (wrapperEvent c 0) = xs.map (wrapperEvent d 0) :=
    List.map_congr_left fun i hi => sameWrapper h i (fun bad => False.elim (away i hi bad))
  have start := fixed [0,1,2,3,4,5,6,7,8,9,10] (by decide)
  have last := fixed [11,12,31,32,33,34,35,36,37,38] (by decide)
  have body (xs : List Nat) (bound : ∀ k ∈ xs, k < c.request.peers) :
      xs.flatMap (iteration c) = xs.flatMap (iteration d) := by
    induction xs with
    | nil => rfl
    | cons k ks ih =>
      rw [List.flatMap_cons,List.flatMap_cons,sameIteration h (bound _ List.mem_cons_self),
        ih (fun j hj => bound _ (List.mem_cons_of_mem _ hj))]
  unfold fullTrace
  rw [start,last,body _ (fun _ hk => List.mem_range.mp hk),h.2.2.2.2.1]

end Libp2p.FanoutClearTopic.RISCV64
