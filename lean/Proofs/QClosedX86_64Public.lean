import Proofs.QClosedX86_64Unique
import Requirements.QClosedX86_64Pairs

namespace Libp2p.QClosed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem SearchRun.pair (x : SearchRun c s t) (y : SearchRun c f g) :
    SearchPair c (s,t) (f,g) := by
  have pub : QConnOf.X86_64.PublicTraceClaim := QConnOf.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,eq⟩ := pub _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm) (x.site.output.trans y.site.output.symm) rfl rfl rfl
  exact eq

theorem ReleaseRun.pair (x : ReleaseRun rights c s t) (y : ReleaseRun rights c f g) :
    ReleasePair c (s,t) (f,g) := by
  have pub : ConnFree.X86_64.PublicTraceClaim := ConnFree.X86_64.equal.publicTrace
  obtain ⟨_,_,_,_,eq⟩ := pub _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  exact eq

theorem PhaseRun.pair {a b : Option Nested} (x : PhaseRun rights c s a t) (y : PhaseRun rights c f b g) :
    PhasePair rights c a b := by
  unfold PhaseRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    rw [x.2,y.2]
    trivial
  · rw [if_neg h] at y
    obtain ⟨_,_,_,_,_,l,rfl⟩ := x
    obtain ⟨_,_,_,_,_,m,rfl⟩ := y
    exact l.ran.pair m.ran

theorem Execution.pair {a b : Report} (x : Execution rights c s a t) (y : Execution rights c f b g) :
    SameTrace rights c a b := by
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
  intro rights c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.QClosed.X86_64
