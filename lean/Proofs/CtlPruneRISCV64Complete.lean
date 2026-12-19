import Proofs.CtlPruneRISCV64Unique
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


variable {pos i : Nat}

theorem depart (e : Boundary c p s) (h : Selected c p s t pos i)
    (found : CtlPrune.target c.a.q = some i) :
    ∃ u ys, Departure c p i t u ys ∧ Waiting c p s u pos i := by
  unfold Departure
  split
  · rename_i active
    obtain ⟨v,run,inv⟩ := invoke e h active
    obtain ⟨u,xs,leave,wait⟩ := removeCall e inv found active
    exact ⟨u,some xs,⟨v,xs,run,leave,rfl⟩,wait⟩
  · rename_i inactive
    exact ⟨t,none,⟨rfl,rfl⟩,bypass h found inactive⟩

theorem backoff (e : Boundary c p s) (h : Waiting c p s t pos i)
    (found : CtlPrune.target c.a.q = some i) :
    ∃ u, Segment c.base c.caller t (backoffEvents c i) u ∧ Returning c p s u pos (c.a.cell i) := by
  unfold backoffEvents
  split
  · exact shortBackoff e h found (by assumption)
  · exact longBackoff e h found (by assumption)

theorem ending (e : Boundary c p s) (h : LocatedRow c p s t pos (CtlPrune.target c.a.q)) :
    ∃ u ys dest, Ending c p t u ys ∧ Returning c p s u pos dest := by
  unfold Ending
  cases found : CtlPrune.target c.a.q <;> rw [found] at h
  · exact ⟨t,none,c.a.cells,⟨rfl,rfl⟩,⟨h.toLooking.toAt,missed h.fresh found⟩⟩
  · obtain ⟨v,first,chosen⟩ := selectRow e h found
    obtain ⟨w,ys,leave,wait⟩ := depart e chosen found
    obtain ⟨u,last,out⟩ := backoff e wait found
    exact ⟨u,ys,_,⟨v,w,first,leave,last⟩,out⟩

theorem runs (c : Call) (valid : PbNext.Valid c.a.q.toRequest) :
    ∃ es, ∀ {p : Mapping} {s : Machine}, Boundary c p s →
      ∃ ys u, Execution c p s es ys u ∧ Good c p s u := by
  obtain ⟨es,parseAll⟩ := parseRun c 0 (c.a.q.input.length+1) (initial c.a.q)
    valid (Nat.zero_le _) (initialSafe _) (by omega)
  refine ⟨es,?_⟩
  intro p s e
  obtain ⟨a,lead,cursor⟩ := enter e
  obtain ⟨b,parsed,pos,done⟩ := parseAll e cursor
  obtain ⟨d,walk,located⟩ := search e done
  obtain ⟨v,ys,dest,stop,ready⟩ := ending e located
  obtain ⟨u,exit,abi,status,frame,out⟩ := finish e ready
  exact ⟨ys,u,⟨a,b,d,v,lead,parsed,walk,stop,exit⟩,⟨status,out⟩,abi,frame⟩

theorem verified (e : Boundary c p s) :
    ∃ es ys u, Execution c p s es ys u ∧ Good c p s u := by
  obtain ⟨es,all⟩ := runs c e.geometry.input
  exact ⟨es,all e⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t e f
  obtain ⟨es,all⟩ := runs c e.geometry.input
  obtain ⟨ys,u,left,_⟩ := all e
  obtain ⟨zs,v,right,_⟩ := all f
  have eq : ys = zs := by
    obtain ⟨_,_,_,_,_,_,_,x,_⟩ := left
    obtain ⟨_,_,_,_,_,_,_,y,_⟩ := right
    exact x.traceEq y
  subst zs
  exact ⟨es,ys,u,v,left,right⟩

end Libp2p.CtlPrune.RISCV64
