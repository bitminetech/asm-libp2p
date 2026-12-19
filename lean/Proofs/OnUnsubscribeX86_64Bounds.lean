import Proofs.OnUnsubscribeX86_64Trace

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem compareBound (c : Call) (i n j : Nat) :
    (compareEvents c i n j).length ≤ 2 + 9*n := by
  induction n generalizing j with
  | zero => simp [compareEvents,matchedEvents]
  | succ n ih =>
    have bound := ih (j+1)
    rw [compareEvents]
    split <;> simp [matchedEvents,letterEvents,sameEvents] <;> omega

theorem rowBound (c : Call) (i : Nat) (fit : c.a.q.name.length ≤ 256) :
    (rowEvents c i).length ≤ 2380 := by
  have bound := compareBound c i c.a.q.name.length 0
  simp only [rowEvents]
  repeat (any_goals split)
  all_goals simp [doneEvents,usedEvents,sizeEvents,matchStartEvents] <;> omega

theorem walkBound (c : Call) (n i : Nat) (fit : c.a.q.name.length ≤ 256) :
    (walkEvents c n i).length ≤ 2 + 2400*n := by
  induction n generalizing i with
  | zero => simp [walkEvents,doneEvents]
  | succ n ih =>
    have bound := ih (i+1)
    have row := rowBound c i fit
    rw [walkEvents]
    split <;> simp [skipEvents] <;> omega

theorem lookupBound (g : Geometry c.a) :
    (lookupEvents c).length ≤ 20 + 2400*c.a.q.count := by
  have bound := walkBound c c.a.q.count 0 g.input.2
  simp [lookupEvents,startEvents];omega

theorem LeaveRun.bound {xs : LeaveTrace} (r : LeaveRun rights c i j t u xs) :
    leaveCost c i j xs ≤ 1006 := by
  rw [leaveCost,r.events]
  exact Nat.le_trans (MeshRemove.X86_64.bound _ _ _) (by decide)

theorem PruneRun.bound {xs : PruneTrace} (x : PruneRun rights c j t u xs) : xs.length ≤ 7061 := by
  rw [x.events]
  exact Nat.le_trans (PruneTo.X86_64.bound x.entry.valid x.ran) (by decide)

theorem AnnounceRun.bound {xs : AnnounceTrace} (x : AnnounceRun rights c i t u xs) :
    xs.length ≤ 11 + 7050*c.a.q.announce.rows.length := by
  rw [x.events]
  have h := GSAnnounce.X86_64.bound x.entry.valid x.ran
  omega

theorem Departure.bound {h : RowTrace} (x : Departure rights c i j t u h) :
    rowCost c i j h ≤ 8120 := by
  unfold Departure at x
  split at x
  · obtain ⟨_,_,_,_,xs,ys,_,a,_,b,_,rfl⟩ := x
    have first := a.bound
    have second := b.bound
    simp [rowCost,moreEvents,memberEvents,nextEvents,pruneEvents,leaveEvents,recoverEvents]
    omega
  · rw [x.2]
    simp [rowCost,moreEvents,memberEvents,nextEvents]

theorem PeersRun.bound {n : Nat} {xs : List RowTrace} (x : PeersRun rights c i n j t u xs) :
    peerCost c i j xs ≤ 2 + 8120*n := by
  induction n generalizing j t xs with
  | zero =>
    rw [PeersRun] at x
    rw [x.2]
    simp [peerCost,moreEvents]
  | succ n ih =>
    rw [PeersRun] at x
    obtain ⟨_,_,_,_,_,_,a,_,b,rfl⟩ := x
    have step := a.bound
    have rest := ih b
    rw [peerCost]
    omega

theorem Ending.bound (g : Geometry c.a) {tr : Report} (x : Ending rights c t u tr) :
    endCost c tr ≤ 75 + 15200*c.a.q.peers := by
  unfold Ending at x
  unfold endCost
  cases hit : OnUnsubscribe.target c.a.q with
  | none => exact Nat.zero_le _
  | some i =>
    rw [hit] at x
    obtain ⟨_,_,cond⟩ := x
    split at cond
    · rename_i yes
      obtain ⟨_,_,_,v,xs,ys,_,a,_,b,_,rfl⟩ := cond
      have loop := a.bound
      have last := b.bound
      rw [(g.announce i ⟨hit,yes⟩).count] at last
      have fin (f : Bool) : (finalEvents c i f).length ≤ 10 := by
        cases f <;> simp [finalEvents,tidyEvents,clearEvents]
      have tail := fin (decide (release c.a i (byteView v.mem)))
      change (selectEvents c i).length + ((prepareEvents c i).length + peerCost c i 0 xs +
        (sendEvents c).length + ys.length + (finalEvents c i (decide (release c.a i (byteView v.mem)))).length) ≤
        75 + 15200*c.a.q.peers
      simp only [selectEvents,prepareEvents,sendEvents,List.length_cons,List.length_nil]
      omega
    · rw [cond.2]
      simp [selectEvents]
      omega

theorem bounded (g : Geometry c.a) {tr : Report} (x : Execution rights c s tr u) :
    Bounded c tr := by
  obtain ⟨_,_,_,_,_,h,_⟩ := x
  have initial := lookupBound g
  have last := h.bound g
  simp only [Bounded,leadEvents,restoreEvents,List.length_cons,List.length_nil]
  omega

end Libp2p.OnUnsubscribe.X86_64
