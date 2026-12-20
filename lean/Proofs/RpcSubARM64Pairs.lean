import Proofs.RpcSubARM64Unique
import Requirements.RpcSubARM64Pairs

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem pieceTrace {k : Stage} {v : State}
    (h : Piece c es s t k) (j : Piece c es u v k) :
    Pair c es (s,t) (u,v) k := by
  cases k with
  | code | parsePacket => exact ⟨h,j⟩
  | remove i =>
    obtain ⟨l,x⟩ := h
    obtain ⟨r,y⟩ := j
    cases x.traceEq y
    exact ⟨_,x,y⟩
  | digest f =>
    change DigestRun c (topic c.a.q f) s t at h
    change DigestRun c (topic c.a.q f) u v at j
    change Hash.ARM64.callTrace c.digest (s,t).1 (topic c.a.q f) = Hash.ARM64.callTrace c.digest (u,v).1 (topic c.a.q f)
    unfold Hash.ARM64.callTrace
    congr 1
    funext pair
    simp only [Hash.ARM64.eventAt,show s.readReg64 Hash.ARM64.x1 = u.readReg64 Hash.ARM64.x1 from h.site.request.trans j.site.request.symm,show s.readReg64 Hash.ARM64.x2 = u.readReg64 Hash.ARM64.x2 from h.site.output.trans j.site.output.symm,h.site.state,h.site.request,h.site.output,j.site.state,j.site.request,j.site.output]
  | find f =>
    change FindRun c f s t at h
    change FindRun c f u v at j
    change TopicFind.ARM64.events c.find (s,t).1 (query c.a.q f) = TopicFind.ARM64.events c.find (u,v).1 (query c.a.q f)
    simp only [TopicFind.ARM64.events,h.site.state,h.site.request,h.site.output,j.site.state,j.site.request,j.site.output]
  | notify f =>
    change NotifyRun c f s t at h
    change NotifyRun c f u v at j
    change PeerTopic.ARM64.events c.notify (s,t).1 (notification c.a.q f) = PeerTopic.ARM64.events c.notify (u,v).1 (notification c.a.q f)
    obtain ⟨_,_,_,_,eq⟩ := PeerTopic.ARM64.publicTrace _ _ _ _ h.entry j.entry
      (h.site.state.trans j.site.state.symm) (h.site.request.trans j.site.request.symm)
      (h.site.output.trans j.site.output.symm)
    exact eq

theorem pathTrace {ks : List Stage} {a b : Report} {v : State}
    (h : Path c es s ks a t) (j : Path c es u ks b v) :
    Pairs c es ks a b := by
  induction h generalizing u b with
  | done => cases j;trivial
  | next one _ ih =>
    cases j with
    | next two rest => exact ⟨pieceTrace one two,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro c s t e d
  obtain ⟨es,run⟩ := complete c e.1.geometry
  obtain ⟨xs,u,a,_⟩ := run e
  obtain ⟨ys,v,b,_⟩ := run d
  exact ⟨es,xs,ys,u,v,a,b,pathTrace a b⟩

theorem verified (e : Entry c s) :
    ∃ es tr u, Execution c s es tr u ∧ Good c s u := by
  obtain ⟨es,run⟩ := complete c e.1.geometry
  exact ⟨es,run e⟩

end Libp2p.RpcSub.ARM64
