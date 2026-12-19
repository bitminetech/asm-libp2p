import Proofs.OnDisconnectRISCV64Public
import Requirements.OnDisconnectRISCV64Equal
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel


theorem peerBound (w : Peer.RISCV64.Call) (p : Mapping) (s : Machine) :
    (Peer.RISCV64.trace w p s).length ≤ 50 := by
  simp only [Peer.RISCV64.trace,Peer.RISCV64.beforeCall,Peer.RISCV64.leafTrace,
    Peer.RISCV64.afterCall,Peer.RISCV64.gateSites,Slot.RISCV64.path,List.length_append,
    List.length_map,List.length_cons,List.length_nil]
  repeat' split
  all_goals decide


theorem iterBound {x : Record} {r : Round} {last : Bool}
    (run : Iteration c p r last s x u) : RoundBound c p r x := by
  obtain ⟨_,_,_,_,a,_,b,_⟩ := run
  exact ⟨a.bound,b.bound⟩

theorem loopBound {rs : List Round} {xs : List Record} (run : Loop c p rs s xs u) :
    xs.length = rs.length + 1 ∧ LoopBound c p rs xs := by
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

theorem bounded {tr : Report} (run : Execution c p s tr u) : Bounded c p tr := by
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

end Libp2p.OnDisconnect.RISCV64
