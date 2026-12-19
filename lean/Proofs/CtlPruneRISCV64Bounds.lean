import Proofs.CtlPruneRISCV64Restore
import Requirements.CtlPruneRISCV64Equal
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem localTiming : sites.all (fun s => timingSafe s.scalar) = true := by
  decide +kernel

variable {i : Nat} {es fs : List Observation} {ys zs : Option LeaveTrace}

theorem compareBound (c : Call) (i n j : Nat) :
    (compareEvents c i n j).length ≤ 2 + 9*n := by
  induction n generalizing j with
  | zero => simp [compareEvents,matchedEvents]
  | succ n ih =>
    have bound := ih (j+1)
    rw [compareEvents]
    split <;> simp [matchedEvents,letterEvents,sameEvents] <;> omega

theorem rowBound (c : Call) (i : Nat) (fit : usable c.a.q) :
    (rowEvents c i).length ≤ 2380 := by
  have bound := compareBound c i (fields c.a.q).size.toNat 0
  unfold usable at fit
  simp only [rowEvents]
  repeat (any_goals split)
  all_goals simp [doneEvents,usedEvents,sizeEvents,matchStartEvents] <;> omega

theorem walkBound (c : Call) (n i : Nat) (fit : usable c.a.q) :
    (walkEvents c n i).length ≤ 2 + 2400*n := by
  induction n generalizing i with
  | zero => simp [walkEvents,doneEvents]
  | succ n ih =>
    have bound := ih (i+1)
    have row := rowBound c i fit
    rw [walkEvents]
    split <;> simp [skipEvents] <;> omega

theorem lookupBound (c : Call) : (lookupEvents c).length ≤ 20 + 2400*c.a.q.count := by
  rw [lookupEvents]
  split
  · rename_i fit
    have bound := walkBound c c.a.q.count 0 fit
    simp [limitEvents,startEvents];omega
  · simp [limitEvents];omega

theorem LeaveRun.bound {xs : LeaveTrace} (r : LeaveRun c p i t u xs) :
    leaveCost c i xs ≤ 1006 := by
  obtain ⟨l,m,n,all⟩ := MeshRemove.RISCV64.verified (c.leave i)
  obtain ⟨v,ok⟩ := all r.entry
  obtain ⟨a,b,d,_⟩ := ok.unique _ _ _ _ r.ran
  rw [leaveCost,a,b,d];exact ok.bound

theorem Ending.bound (r : Ending c p s t ys) : endingCost c ys ≤ 1040 := by
  unfold Ending at r
  unfold endingCost
  cases found : CtlPrune.target c.a.q with
  | none => exact Nat.zero_le _
  | some i =>
    rw [found] at r
    obtain ⟨a,b,_,dep,_⟩ := r
    have back : (backoffEvents c i).length ≤ 10 := by
      unfold backoffEvents
      split <;> simp [timeoutEvents,extendEvents]
    unfold Departure at dep
    split at dep
    · obtain ⟨x,xs,_,run,rfl⟩ := dep
      have h := run.bound
      change (selectEvents c i).length + (backoffEvents c i).length + ((removeEvents c).length + leaveCost c i xs) ≤ 1040
      simp [selectEvents,removeEvents];omega
    · rw [dep.2]
      change (selectEvents c i).length + (backoffEvents c i).length + 0 ≤ 1040
      simp [selectEvents];omega

theorem bounded (r : Execution c p s es ys u) : Bounded c es ys := by
  obtain ⟨a,b,d,v,_,dec,_,tail,_⟩ := r
  have first := dec.bound
  have mid := lookupBound c
  have last := tail.bound
  simp [Bounded,leadEvents,restoreEvents];omega

end Libp2p.CtlPrune.RISCV64
