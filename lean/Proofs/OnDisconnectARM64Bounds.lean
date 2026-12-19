import Proofs.OnDisconnectARM64Public
import Requirements.OnDisconnectARM64Equal

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem peerBound (base : Word) (s : State) (g : Peer.Geometry) :
    (Peer.ARM64.fullTrace base s g).length ≤ 48 := by
  simp only [Peer.ARM64.fullTrace,Peer.ARM64.setupTrace,Peer.ARM64.leafTrace,Peer.ARM64.returnTrace,
    Peer.ARM64.leafPath,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.ARM64.beforeRange,Slot.ARM64.epilogue,Slot.ARM64.inRange,Slot.ARM64.generationMatches] <;> decide


theorem iterBound {x : Record} {r : Round} {last : Bool}
    (run : Iteration c r last s x u) : RoundBound c r x := by
  obtain ⟨_,_,_,_,a,_,b,_⟩ := run
  exact ⟨a.bound,b.bound⟩

theorem loopBound {rs : List Round} {xs : List Record} (run : Loop c rs s xs u) :
    xs.length = rs.length + 1 ∧ LoopBound c rs xs := by
  induction rs generalizing xs s with
  | nil =>
    cases xs with
    | nil => simp [Loop] at run
    | cons x xs =>
      cases xs with
      | cons => simp [Loop] at run
      | nil =>
        rw [Loop] at run
        rw [LoopBound]
        exact ⟨rfl,iterBound run⟩
  | cons r rs ih =>
    cases xs with
    | nil => simp [Loop] at run
    | cons x xs =>
      rw [Loop] at run
      obtain ⟨_,one,rest⟩ := run
      obtain ⟨len,bnd⟩ := ih rest
      rw [LoopBound]
      exact ⟨by simp [len],iterBound one,bnd⟩

theorem bounded {tr : Report} (run : Execution c s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,_,_,_,body,_⟩ := run
  refine ⟨?_,?_,peerBound _ _ _,?_⟩
  · simp [beginEvents,leadEvents,preparePeerEvents,searchCallEvents,checkEvents,readPeerEvents,
      absentEvents,setupEvents,getPeerEvents,getPrimaryEvents,savePrimaryEvents,setKeyEvents,restoreEvents]
  · intro last
    cases last <;> simp [probeEvents,findArgsEvents,otherCallEvents,selectEvents,readOtherEvents,
      chooseEvents,useFirstEvents,closeArgsEvents,closeCallEvents,retryEvents,readAgainEvents,repeatCloseEvents]
  · unfold Body at body
    split at body <;> rename_i cond
    · rw [if_pos cond]; exact body.1
    · obtain ⟨_,_,loop⟩ := body
      rw [if_neg cond]
      exact loopBound loop

end Libp2p.OnDisconnect.ARM64
