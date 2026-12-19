import Proofs.QClosedX86_64Complete

namespace Libp2p.QClosed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

private theorem detStep {base : Word} {a b}
    (x : QConnOf.X86_64.ObservedStep base s t a) (y : QConnOf.X86_64.ObservedStep base s u b) : t = u := by
  cases x with
  | exec _ _ f =>
    cases y with
    | exec _ _ g =>
      have eq := Option.some.inj (f.symm.trans g)
      rw [eq]

private theorem detRetire {base : Word} {a b}
    (x : QConnOf.X86_64.Retires base a s t) (y : QConnOf.X86_64.Retires base b s u)
    (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next a _ ih =>
    cases y with
    | done => simp at len
    | next b rest =>
      cases detStep a b
      exact ih rest (Nat.succ.inj len)

theorem SearchRun.unique (x : SearchRun c s t) (y : SearchRun c s u) : t = u :=
  detRetire x.ran y.ran rfl

theorem PhaseRun.unique {a b : Option Nested} (x : PhaseRun rights c s a t) (y : PhaseRun rights c s b u) : t = u := by
  unfold PhaseRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    exact segment_unique x.1 y.1 rfl
  · rw [if_neg h] at y
    obtain ⟨_,_,_,p,q,r,_⟩ := x
    obtain ⟨_,_,_,p',q',r',_⟩ := y
    cases segment_unique p p' rfl
    cases segment_unique q q' rfl
    exact r.ran.unique r'.ran

theorem RouteRun.unique {a b : Report} (x : RouteRun rights c s a t) (y : RouteRun rights c s b u) : t = u := by
  unfold RouteRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    exact x.1.symm.trans y.1
  · rw [if_neg h] at y
    obtain ⟨_,_,p,q,r,_⟩ := x
    obtain ⟨_,_,p',q',r',_⟩ := y
    cases p.unique p'
    cases segment_unique q q' rfl
    exact ConnFree.X86_64.unique r.ran r'.ran

theorem Execution.unique {a b : Report} (x : Execution rights c s a t) (y : Execution rights c s b u) : t = u := by
  rcases a with ⟨⟨_,_⟩,_,_⟩
  rcases b with ⟨⟨_,_⟩,_,_⟩
  obtain ⟨_,_,l,p,q,r,last⟩ := x
  obtain ⟨_,_,l',p',q',r',last'⟩ := y
  dsimp only at l l' p p' q q'
  cases segment_unique l l' rfl
  cases p.unique p'
  cases segment_unique q q' rfl
  cases r.unique r'
  exact segment_unique last last' rfl


end Libp2p.QClosed.X86_64
