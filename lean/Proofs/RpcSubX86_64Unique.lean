import Proofs.RpcSubX86_64Complete

namespace Libp2p.RpcSub.X86_64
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

private theorem stepHash {b : Val} {event other : Hash.X86_64.Event}
    (a : Hash.X86_64.ObservedStep b s t event) (b' : Hash.X86_64.ObservedStep b s u other) : t = u := by
  cases a with
  | exec _ _ f =>
    cases b' with
    | exec _ _ g =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runHash {b : Val} {xs : List Hash.X86_64.Event}
    (a : Hash.X86_64.Retires b xs s t) (b' : Hash.X86_64.Retires b xs s u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepHash step step'
      exact ih rest


variable {l r : LeaveTrace} {i : Nat} {v : Cpu}

theorem LeaveRun.unique (x : LeaveRun rights c i s t l)
    (y : LeaveRun rights c i s u r) : t = u := by
  exact MeshRemove.X86_64.unique x.ran y.ran

theorem LeaveRun.traceEq (x : LeaveRun rights c i s t l)
    (y : LeaveRun rights c i u v r) : l = r := by
  obtain ⟨_,_,_,_,eq⟩ := MeshRemove.X86_64.publicTrace _ _ _ _ _ x.entry y.entry
    (x.site.state.trans y.site.state.symm)
    (x.site.request.trans y.site.request.symm)
    (x.site.output.trans y.site.output.symm)
    (x.site.time.trans y.site.time.symm)
    (x.site.stack.trans y.site.stack.symm)
  exact x.events.trans (eq.trans y.events.symm)


theorem Piece.unique {k : Stage} {fs : List Observation}
    (x : Piece rights c es s t k) (y : Piece rights c fs s u k) : t = u := by
  cases k with
  | code => exact segment_unique x y rfl
  | parsePacket => exact Decoding.unique x y
  | digest f =>
    change DigestRun c (topic c.a.q f) s t at x
    change DigestRun c (topic c.a.q f) s u at y
    exact runHash x.ran y.ran
  | find f =>
    change FindRun rights c f s t at x
    change FindRun rights c f s u at y
    obtain ⟨_,_,_,det,_⟩ := TopicFind.X86_64.equal.termination _ _ _ _ x.entry
    exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

  | notify f =>
    change NotifyRun rights c f s t at x
    change NotifyRun rights c f s u at y
    obtain ⟨_,_,_,det⟩ := PeerTopic.X86_64.equal.termination _ _ _ _ x.entry
    exact (det _ x.ran).trans (det _ y.ran).symm
  | remove i =>
    obtain ⟨_,h⟩ := x
    obtain ⟨_,j⟩ := y
    exact h.unique j

theorem Path.unique {ks : List Stage} {a b : Report} {fs : List Observation}
    (x : Path rights c es s ks a t) (y : Path rights c fs s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report} {fs : List Observation}
    (x : Execution rights c s es a t) (y : Execution rights c s fs b u) : t = u := Path.unique x y

end Libp2p.RpcSub.X86_64
