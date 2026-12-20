import Proofs.MplexFrameARM64Complete

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


private theorem stepFind {b : Word} {event other : MuxFind.ARM64.Observation}
    (a : MuxFind.ARM64.ObservedStep b s event t) (b' : MuxFind.ARM64.ObservedStep b s other u) : t = u := by
  cases a with
  | retire _ _ f _ =>
    cases b' with
    | retire _ _ g _ =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runFind {b : Word} {xs : List MuxFind.ARM64.Observation}
    (a : MuxFind.ARM64.ObservedRun b s xs t) (b' : MuxFind.ARM64.ObservedRun b s xs u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepFind step step'
      exact ih rest


theorem FindRun.unique (x : FindRun c s t) (y : FindRun c s u) : t = u := by
  exact runFind x.ran y.ran

private theorem stepIndex {b : Program} {event other : StreamIndex.ARM64.Access}
    (a : StreamIndex.ARM64.ObservedStep b s t event) (b' : StreamIndex.ARM64.ObservedStep b s u other) : t = u := by
  cases a with
  | exec _ f _ _ =>
    cases b' with
    | exec _ g _ _ =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runIndex {b : Program} {xs : List StreamIndex.ARM64.Access}
    (a : StreamIndex.ARM64.Retires b xs s t) (b' : StreamIndex.ARM64.Retires b xs s u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepIndex step step'
      exact ih rest


theorem IndexRun.unique (x : IndexRun c s t) (y : IndexRun c s u) : t = u := by
  exact runIndex x.ran y.ran

private theorem stepReset {b : Program} {event other : MuxRst.ARM64.Access}
    (a : MuxRst.ARM64.ObservedStep b s t event) (b' : MuxRst.ARM64.ObservedStep b s u other) : t = u := by
  cases a with
  | exec _ f _ _ =>
    cases b' with
    | exec _ g _ _ =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runReset {b : Program} {xs : List MuxRst.ARM64.Access}
    (a : MuxRst.ARM64.Retires b xs s t) (b' : MuxRst.ARM64.Retires b xs s u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepReset step step'
      exact ih rest


theorem ResetRun.unique (x : ResetRun c s t) (y : ResetRun c s u) : t = u := by
  exact runReset x.ran y.ran

theorem CreateRun.unique (x : CreateRun c s t) (y : CreateRun c s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := StreamNew.ARM64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FinishRun.unique (x : FinishRun c s t) (y : FinishRun c s u) : t = u := by
  obtain ⟨_,_,det,_⟩ := MuxEndFrame.ARM64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem Piece.unique {k : Stage} {a b : Nested}
    (x : Piece c s t a k) (y : Piece c s u b k) : t = u := by
  cases k with
  | code => exact segment_unique x.2 y.2 rfl
  | find => exact FindRun.unique x.2 y.2
  | create => exact CreateRun.unique x.2 y.2
  | resolve => exact IndexRun.unique x.2 y.2
  | reset => exact ResetRun.unique x.2 y.2
  | closeFrame => exact FinishRun.unique x.2 y.2
  | fail =>
    obtain ⟨_,_,a'⟩ := x
    obtain ⟨_,_,b'⟩ := y
    exact a'.ran.unique b'.ran

theorem Path.unique {ks : List Stage} {a b : Report}
    (x : Path c s ks a t) (y : Path c s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report}
    (x : Execution c s a t) (y : Execution c s b u) : t = u := Path.unique x y

end Libp2p.MplexFrame.ARM64
