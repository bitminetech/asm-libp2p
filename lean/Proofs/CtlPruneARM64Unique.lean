import Proofs.CtlPruneARM64Bounds

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {i : Nat} {es fs : List Observation} {ys zs : Option LeaveTrace}
variable {l r : LeaveTrace} {v : State}

theorem LeaveRun.unique (x : LeaveRun c i s t l)
    (y : LeaveRun c i s u r) : t = u := by
  exact MeshRemove.ARM64.unique x.ran y.ran

theorem LeaveRun.traceEq (x : LeaveRun c i s t l)
    (y : LeaveRun c i u v r) : l = r := by
  obtain ⟨_,_,_,_,eq⟩ := MeshRemove.ARM64.publicTrace _ _ _ _ x.entry y.entry
    (x.stack.trans y.stack.symm)
    (x.cell.trans y.cell.symm)
    (x.topic.trans y.topic.symm)
    (x.clock.trans y.clock.symm)
    (x.scoring.trans y.scoring.symm)
  exact x.events.trans (eq.trans y.events.symm)

theorem Departure.unique (x : Departure c i s t ys)
    (y : Departure c i s u zs) : t = u := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨a,_,sa,left,_⟩ := x
    obtain ⟨b,_,sb,right,_⟩ := y
    cases segment_unique sa sb rfl
    exact left.unique right
  · rw [if_neg cond] at y
    exact x.1.trans y.1.symm

theorem Ending.unique (x : Ending c s t ys)
    (y : Ending c s u zs) : t = u := by
  unfold Ending at x y
  cases found : CtlPrune.target c.a.q <;> rw [found] at x y
  · exact x.1.trans y.1.symm
  · obtain ⟨_,_,sa,xa,ta⟩ := x
    obtain ⟨_,_,sb,xb,tb⟩ := y
    cases segment_unique sa sb rfl
    cases xa.unique xb
    exact segment_unique ta tb rfl

theorem Ending.traceEq (x : Ending c s t ys)
    (y : Ending c u v zs) : ys = zs := by
  unfold Ending at x y
  cases found : CtlPrune.target c.a.q <;> rw [found] at x y
  · exact x.2.trans y.2.symm
  · obtain ⟨_,_,_,xa,_⟩ := x
    obtain ⟨_,_,_,xb,_⟩ := y
    unfold Departure at xa xb
    split at xa <;> rename_i cond
    · rw [if_pos cond] at xb
      obtain ⟨_,_,_,left,rfl⟩ := xa
      obtain ⟨_,_,_,right,rfl⟩ := xb
      exact congrArg some (left.traceEq right)
    · rw [if_neg cond] at xb
      exact xa.2.trans xb.2.symm

theorem Execution.unique (x : Execution c s es ys t)
    (y : Execution c s fs zs u) : t = u := by
  obtain ⟨_,_,_,_,one,two,three,four,five⟩ := x
  obtain ⟨_,_,_,_,a,b,d,f,g⟩ := y
  cases segment_unique one a rfl
  cases two.unique b
  cases segment_unique three d rfl
  cases four.unique f
  exact segment_unique five g rfl

end Libp2p.CtlPrune.ARM64
