import Proofs.RpcPartialX86_64Unique
import Requirements.RpcPartialX86_64Pairs

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem pieceTrace {k : Stage} {v : Cpu}
    (h : Piece rights c es s t k) (j : Piece rights c es u v k) :
    Pair rights c es (s,t) (u,v) k := by
  cases k with
  | code | parsePacket => exact ⟨h,j⟩
  | digest f =>
    change DigestRun c (topic c.a.q f) s t at h
    change DigestRun c (topic c.a.q f) u v at j
    change Hash.X86_64.callTrace c.digest (s,t).1 (topic c.a.q f) = Hash.X86_64.callTrace c.digest (u,v).1 (topic c.a.q f)
    unfold Hash.X86_64.callTrace
    congr 1
    funext pair
    simp only [Hash.X86_64.eventAt,h.site.state,h.site.request,h.site.output,h.site.stack,j.site.state,j.site.request,j.site.output,j.site.stack]
  | find f =>
    change FindRun rights c f s t at h
    change FindRun rights c f u v at j
    change TopicFind.X86_64.events c.find (s,t).1 (query c.a.q f) = TopicFind.X86_64.events c.find (u,v).1 (query c.a.q f)
    simp only [TopicFind.X86_64.events,h.site.state,h.site.request,h.site.output,h.site.stack,j.site.state,j.site.request,j.site.output,j.site.stack]
  | reserve f =>
    change ActionRun rights c f s t at h
    change ActionRun rights c f u v at j
    change ActionReserve.X86_64.events c.reserve (s,t).1 (action c.a.q f) = ActionReserve.X86_64.events c.reserve (u,v).1 (action c.a.q f)
    simp only [ActionReserve.X86_64.events,h.site.state,h.site.request,h.site.stack,j.site.state,j.site.request,j.site.stack]

theorem pathTrace {ks : List Stage} {a b : Report} {v : Cpu}
    (h : Path rights c es s ks a t) (j : Path rights c es u ks b v) :
    Pairs rights c es ks a b := by
  induction h generalizing u b with
  | done => cases j;trivial
  | next one _ ih =>
    cases j with
    | next two rest => exact ⟨pieceTrace one two,ih rest⟩

theorem publicTrace : PublicTraceClaim := by
  intro rights c s t e d
  obtain ⟨es,run⟩ := complete rights c e.1.geometry
  obtain ⟨xs,u,a,_⟩ := run e
  obtain ⟨ys,v,b,_⟩ := run d
  exact ⟨es,xs,ys,u,v,a,b,pathTrace a.1 b.1⟩

theorem verified (e : Entry rights c s) :
    ∃ es tr u, Execution rights c s es tr u ∧ Good c s u := by
  obtain ⟨es,run⟩ := complete rights c e.1.geometry
  exact ⟨es,run e⟩

end Libp2p.RpcPartial.X86_64
