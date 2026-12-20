import Proofs.YamuxFrameX86_64Complete

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


private theorem stepIndex {b : Val} {event other : StreamIndex.X86_64.Event}
    (a : StreamIndex.X86_64.ObservedStep b s t event) (b' : StreamIndex.X86_64.ObservedStep b s u other) : t = u := by
  cases a with
  | exec _ _ f =>
    cases b' with
    | exec _ _ g =>
      rw [Option.some.inj (f.symm.trans g)]

private theorem runIndex {b : Val} {xs : List StreamIndex.X86_64.Event}
    (a : StreamIndex.X86_64.Retires b xs s t) (b' : StreamIndex.X86_64.Retires b xs s u) : t = u := by
  induction a generalizing u with
  | done => cases b';rfl
  | next step _ ih =>
    cases b' with
    | next step' rest =>
      cases stepIndex step step'
      exact ih rest


theorem IndexRun.unique (x : IndexRun c s t) (y : IndexRun c s u) : t = u := by
  exact runIndex x.ran y.ran

theorem ChooseRun.unique (x : ChooseRun rights c s t) (y : ChooseRun rights c s u) : t = u := by
  obtain ⟨_,_,det,_⟩ := YamuxStream.X86_64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FinishRun.unique (x : FinishRun rights c s t) (y : FinishRun rights c s u) : t = u := by
  obtain ⟨_,_,det,_⟩ := MuxEndFrame.X86_64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem Piece.unique {k : Stage} {a b : Nested}
    (x : Piece rights c s t a k) (y : Piece rights c s u b k) : t = u := by
  cases k with
  | code => exact segment_unique x.2 y.2 rfl
  | choose => exact ChooseRun.unique x.2 y.2
  | resolve => exact IndexRun.unique x.2 y.2
  | closeFrame => exact FinishRun.unique x.2 y.2
  | fail =>
    obtain ⟨_,_,a'⟩ := x
    obtain ⟨_,_,b'⟩ := y
    exact a'.ran.unique b'.ran

theorem Path.unique {ks : List Stage} {a b : Report}
    (x : Path rights c s ks a t) (y : Path rights c s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report}
    (x : Execution rights c s a t) (y : Execution rights c s b u) : t = u := Path.unique x y

end Libp2p.YamuxFrame.X86_64
