import Proofs.RpcSubARM64Complete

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

private theorem stepHash {b : Program} {event other : Hash.ARM64.Access}
    (a : Hash.ARM64.ObservedStep b s t event) (b' : Hash.ARM64.ObservedStep b s u other) : t = u := by
  cases a with
  | exec _ _ f _ _ =>
    cases b' with
    | exec _ _ g _ _ =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runHash {b : Program} {xs : List Hash.ARM64.Access}
    (a : Hash.ARM64.Retires b xs s t) (b' : Hash.ARM64.Retires b xs s u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepHash step step'
      exact ih rest


theorem findDetermined {base : Word} {xs ys : List TopicFind.ARM64.Observation}
    (one : TopicFind.ARM64.ObservedRun base s xs t)
    (two : TopicFind.ARM64.ObservedRun base s ys u)
    (eq : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ ih =>
    cases two with
    | done => simp at eq
    | next b tail =>
      cases a with
      | retire _ _ f _ =>
        cases b with
        | retire _ _ g _ =>
          rw [← Option.some.inj (f.symm.trans g)] at tail
          exact ih tail (Nat.succ.inj eq)


variable {l r : LeaveTrace} {i : Nat} {v : State}

theorem LeaveRun.unique (x : LeaveRun c i s t l)
    (y : LeaveRun c i s u r) : t = u := by
  exact MeshRemove.ARM64.unique x.ran y.ran

theorem LeaveRun.traceEq (x : LeaveRun c i s t l)
    (y : LeaveRun c i u v r) : l = r := by
  obtain ⟨_,_,_,_,eq⟩ := MeshRemove.ARM64.publicTrace _ _ _ _ x.entry y.entry
    (x.site.stack.trans y.site.stack.symm)
    (x.site.state.trans y.site.state.symm)
    (x.site.request.trans y.site.request.symm)
    (x.site.output.trans y.site.output.symm)
    (x.site.time.trans y.site.time.symm)
  exact x.events.trans (eq.trans y.events.symm)


theorem Piece.unique {k : Stage} {fs : List Observation}
    (x : Piece c es s t k) (y : Piece c fs s u k) : t = u := by
  cases k with
  | code => exact segment_unique x y rfl
  | parsePacket => exact Decoding.unique x y
  | digest f =>
    change DigestRun c (topic c.a.q f) s t at x
    change DigestRun c (topic c.a.q f) s u at y
    exact runHash x.ran y.ran
  | find f =>
    change FindRun c f s t at x
    change FindRun c f s u at y
    exact findDetermined x.ran y.ran rfl

  | notify f =>
    change NotifyRun c f s t at x
    change NotifyRun c f s u at y
    obtain ⟨_,_,_,det⟩ := PeerTopic.ARM64.equal.termination _ _ _ x.entry
    exact (det _ x.ran).trans (det _ y.ran).symm
  | remove i =>
    obtain ⟨_,h⟩ := x
    obtain ⟨_,j⟩ := y
    exact h.unique j

theorem Path.unique {ks : List Stage} {a b : Report} {fs : List Observation}
    (x : Path c es s ks a t) (y : Path c fs s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report} {fs : List Observation}
    (x : Execution c s es a t) (y : Execution c s fs b u) : t = u := Path.unique x y

end Libp2p.RpcSub.ARM64
