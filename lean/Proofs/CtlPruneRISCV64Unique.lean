import Proofs.CtlPruneRISCV64Bounds
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {i : Nat} {es fs : List Observation} {ys zs : Option LeaveTrace}
variable {l r : LeaveTrace} {v : Machine} {q : Mapping}

theorem LeaveRun.unique (x : LeaveRun c p i s t l)
    (y : LeaveRun c p i s u r) : t = u := by
  obtain ⟨_,_,_,_,_,ok⟩ := MeshRemove.RISCV64.checked x.entry
  exact (ok.unique _ _ _ _ x.ran).2.2.2.trans (ok.unique _ _ _ _ y.ran).2.2.2.symm

theorem LeaveRun.traceEq (x : LeaveRun c p i s t l)
    (y : LeaveRun c q i u v r) : l = r := by
  obtain ⟨_,_,_,all⟩ := MeshRemove.RISCV64.verified (c.leave i)
  obtain ⟨_,left⟩ := all x.entry
  obtain ⟨_,right⟩ := all y.entry
  obtain ⟨a,b,d,_⟩ := left.unique _ _ _ _ x.ran
  obtain ⟨f,g,h,_⟩ := right.unique _ _ _ _ y.ran
  exact Prod.ext (a.trans f.symm) (Prod.ext (b.trans g.symm) (d.trans h.symm))

theorem Departure.unique (x : Departure c p i s t ys)
    (y : Departure c p i s u zs) : t = u := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨a,_,sa,left,_⟩ := x
    obtain ⟨b,_,sb,right,_⟩ := y
    cases segment_unique sa sb rfl
    exact left.unique right
  · rw [if_neg cond] at y
    exact x.1.trans y.1.symm

theorem Ending.unique (x : Ending c p s t ys)
    (y : Ending c p s u zs) : t = u := by
  unfold Ending at x y
  cases found : CtlPrune.target c.a.q <;> rw [found] at x y
  · exact x.1.trans y.1.symm
  · obtain ⟨_,_,sa,xa,ta⟩ := x
    obtain ⟨_,_,sb,xb,tb⟩ := y
    cases segment_unique sa sb rfl
    cases xa.unique xb
    exact segment_unique ta tb rfl

theorem Ending.traceEq (x : Ending c p s t ys)
    (y : Ending c q u v zs) : ys = zs := by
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

theorem Execution.unique (x : Execution c p s es ys t)
    (y : Execution c p s fs zs u) : t = u := by
  obtain ⟨_,_,_,_,one,two,three,four,five⟩ := x
  obtain ⟨_,_,_,_,a,b,d,f,g⟩ := y
  cases segment_unique one a rfl
  cases two.unique b
  cases segment_unique three d rfl
  cases four.unique f
  exact segment_unique five g rfl

end Libp2p.CtlPrune.RISCV64
