import Proofs.ConnCloseARM64Unique
import Requirements.ConnCloseARM64Pairs

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : State}

theorem HandleRun.pair (x : HandleRun c s t) (y : HandleRun c f g) :
    HandlePair c (s,t) (f,g) := by
  obtain ⟨_,_,_,_,eq⟩ := ConnHandle.ARM64.equal.publicTrace _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm)
  exact eq

theorem SendRun.pair (x : SendRun c s t) (y : SendRun c f g) :
    SendPair c (s,t) (f,g) := by
  obtain ⟨_,_,_,_,eq⟩ := ConnSendClose.ARM64.equal.publicTrace _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm)
  exact eq

theorem Execution.pair {a b : Report} (x : Execution c s a t) (y : Execution c f b g) :
    SameTrace c a b := by
  obtain ⟨_,_,_,l,_⟩ := x
  obtain ⟨_,_,_,m,_⟩ := y
  unfold RouteRun at l m
  by_cases live : active c.a.q
  · rw [if_pos live] at l m
    obtain ⟨i,rfl,_,d,_,h,_,z,eq⟩ := l
    obtain ⟨j,rfl,_,d',_,h',_,z',eq'⟩ := m
    rw [← eq] at z
    rw [← eq'] at z'
    exact ⟨d.ran.pair d'.ran,h.pair h',z.pair z'⟩
  rw [if_neg live] at l m
  rw [l.1,m.1]
  exact trivial

theorem publicTrace : PublicTraceClaim := by
  intro c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.ConnClose.ARM64
