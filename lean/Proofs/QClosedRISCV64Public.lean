import Proofs.QClosedRISCV64Unique
import Requirements.QClosedRISCV64Pairs
noncomputable section

namespace Libp2p.QClosed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Machine}

theorem SearchRun.pair (x : SearchRun c p s t) (y : SearchRun c p f g) :
    SearchPair c (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem ReleaseRun.pair (x : ReleaseRun c p s t) (y : ReleaseRun c p f g) :
    ReleasePair c p (s,t) (f,g) := by
  exact ⟨x.ran,y.ran⟩

theorem PhaseRun.pair {a b : Option Nested} (x : PhaseRun c p s a t) (y : PhaseRun c p f b g) :
    PhasePair c p a b := by
  unfold PhaseRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    rw [x.2,y.2]
    trivial
  · rw [if_neg h] at y
    obtain ⟨_,_,_,_,_,l,rfl⟩ := x
    obtain ⟨_,_,_,_,_,m,rfl⟩ := y
    exact l.ran.pair m.ran

theorem Execution.pair {a b : Report} (x : Execution c p s a t) (y : Execution c p f b g) :
    SameTrace c p a b := by
  obtain ⟨_,_,_,l,_,r,_⟩ := x
  obtain ⟨_,_,_,m,_,q,_⟩ := y
  refine ⟨l.pair m,?_⟩
  unfold RouteRun at r q
  split at r <;> rename_i h
  · rw [if_pos h] at q
    rw [r.2.1,q.2.1,r.2.2,q.2.2]
    exact ⟨trivial,trivial⟩
  · rw [if_neg h] at q
    obtain ⟨_,_,p,_,d,eq⟩ := r
    obtain ⟨_,_,p',_,d',eq'⟩ := q
    rw [eq,eq']
    exact ⟨p.pair p',d.pair d'⟩

theorem publicTrace : PublicTraceClaim := by
  intro c p s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.QClosed.RISCV64
