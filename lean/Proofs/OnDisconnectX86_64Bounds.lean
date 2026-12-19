import Proofs.OnDisconnectX86_64Public
import Requirements.OnDisconnectX86_64Equal

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem peerBound (base : Word) (s : Cpu) (g : Peer.Geometry) :
    (Peer.X86_64.trace base s g).length ≤ 48 := by
  simp only [Peer.X86_64.trace,Peer.X86_64.setupTrace,Peer.X86_64.leafTrace,Peer.X86_64.returnTrace,
    Slot.X86_64.trace,Slot.X86_64.path,List.length_append,List.length_map,List.length_range]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,  Slot.X86_64.beforeRange,Slot.X86_64.epilogue,Slot.X86_64.indexed,Slot.X86_64.matched] <;> decide


theorem iterBound {x : Record} {r : Round} {last : Bool}
    (run : Iteration rights c r last s x u) : RoundBound c r x := by
  obtain ⟨_,_,_,_,a,_,b,_⟩ := run
  exact ⟨a.bound,b.bound⟩

theorem loopBound {rs : List Round} {xs : List Record} (run : Loop rights c rs s xs u) :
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

theorem bounded {tr : Report} (run : Execution rights c s tr u) : Bounded c tr := by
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

end Libp2p.OnDisconnect.X86_64
