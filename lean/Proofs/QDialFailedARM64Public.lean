import Proofs.QDialFailedARM64Unique
import Requirements.QDialFailedARM64Pairs

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : State}

theorem SearchRun.pair (x : SearchRun c s t) (y : SearchRun c f g) :
    SearchPair c (s,t) (f,g) := by
  have pub : Conn.ARM64.PublicTraceClaim := Conn.ARM64.equal.publicTrace
  have hx : s.mem.read64 c.a.input = c.a.q.lookup.handle := x.input.handle
  have hy : f.mem.read64 c.a.input = c.a.q.lookup.handle := y.input.handle
  refine (pub _ _ _ _ _ x.entry y.entry (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm) (by
    simp only [Conn.ARM64.handle,Conn.ARM64.headerAt,Conn.ARM64.input,Conn.ARM64.node,x.site.request,y.site.request]
    exact hx.trans hy.symm) ?_).choose_spec.choose_spec.2.2
  simp only [Conn.ARM64.handle,Conn.ARM64.headerAt,Conn.ARM64.input,Conn.ARM64.node,x.site.request,y.site.request,x.site.state,y.site.state]
  skip
  rw [hx,hy]
  intro fit
  exact (x.input.candidate fit).trans (y.input.candidate fit).symm

theorem ReleaseRun.pair (x : ReleaseRun c s t) (y : ReleaseRun c f g) :
    ReleasePair c (s,t) (f,g) := by
  have pub : ConnFree.ARM64.PublicTraceClaim := ConnFree.ARM64.equal.publicTrace
  obtain ⟨_,_,_,_,eq⟩ := pub _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.stack.trans y.site.stack.symm)
  exact eq

theorem ReasonRun.pair (x : ReasonRun c s t) (y : ReasonRun c f g) :
    ReasonPair c (s,t) (f,g) := by
  obtain ⟨_,_,_,_,same⟩ := QReason.ARM64.equal.publicTrace _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.link.trans y.site.link.symm)
  exact same

theorem PhaseRun.pair {a b : Option Nested} (x : PhaseRun c s a t) (y : PhaseRun c f b g) :
    PhasePair c a b := by
  obtain ⟨_,_,_,_,_,_,_,l,_,r,rfl⟩ := x
  obtain ⟨_,_,_,_,_,_,_,m,_,q,rfl⟩ := y
  exact ⟨l.pair m,r.ran.pair q.ran⟩

theorem Execution.pair {a b : Report} (x : Execution c s a t) (y : Execution c f b g) :
    SameTrace c a b := by
  obtain ⟨_,_,_,l,_,r,_⟩ := x
  obtain ⟨_,_,_,m,_,q,_⟩ := y
  refine ⟨l.pair m,?_⟩
  unfold RouteRun at r q
  split at r <;> rename_i h
  · rw [if_pos h] at q
    rw [r.2.1,q.2.1,r.2.2,q.2.2]
    exact ⟨trivial,trivial⟩
  · rw [if_neg h] at q
    split at r <;> rename_i h'
    · rw [if_pos h'] at q
      rw [r.2.1,q.2.1,r.2.2,q.2.2]
      exact ⟨trivial,trivial⟩
    rw [if_neg h'] at q
    obtain ⟨_,_,p,_,d,eq⟩ := r
    obtain ⟨_,_,p',_,d',eq'⟩ := q
    rw [eq,eq']
    exact ⟨p.pair p',d.pair d'⟩

theorem publicTrace : PublicTraceClaim := by
  intro c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.QDialFailed.ARM64
