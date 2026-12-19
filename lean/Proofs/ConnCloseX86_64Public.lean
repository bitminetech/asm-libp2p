import Proofs.ConnCloseX86_64Unique
import Requirements.ConnCloseX86_64Pairs

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {f g : Cpu}

theorem HandleRun.pair (x : HandleRun c s t) (y : HandleRun c f g) :
    HandlePair c (s,t) (f,g) := by
  obtain ⟨_,_,_,_,eq⟩ := ConnHandle.X86_64.equal.publicTrace _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm)
  exact eq

theorem SendRun.pair (x : SendRun rights c s t) (y : SendRun rights c f g) :
    SendPair c (s,t) (f,g) := by
  obtain ⟨_,_,_,_,eq⟩ := ConnSendClose.X86_64.equal.publicTrace _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm) (x.site.request.trans y.site.request.symm) (x.site.output.trans y.site.output.symm) (x.site.stack.trans y.site.stack.symm)
  exact eq

theorem Execution.pair {a b : Report} (x : Execution rights c s a t) (y : Execution rights c f b g) :
    SameTrace rights c a b := by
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
  intro rights c s t h e
  obtain ⟨xs,u,x,_⟩ := verified h
  obtain ⟨ys,v,y,_⟩ := verified e
  exact ⟨xs,ys,u,v,x,y,x.pair y⟩

end Libp2p.ConnClose.X86_64
