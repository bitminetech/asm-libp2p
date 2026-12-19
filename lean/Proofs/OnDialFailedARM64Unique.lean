import Proofs.OnDialFailedARM64Complete

namespace Libp2p.OnDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem SearchRun.unique (x : SearchRun c s t) (y : SearchRun c s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := Conn.ARM64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem PhaseRun.unique {a b : Option Nested} (x : PhaseRun c s a t) (y : PhaseRun c s b u) : t = u := by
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

theorem RouteRun.unique {a b : Report} (x : RouteRun c s a t) (y : RouteRun c s b u) : t = u := by
  unfold RouteRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    exact x.1.symm.trans y.1
  · rw [if_neg h] at y
    split at x <;> rename_i h'
    · rw [if_pos h'] at y
      exact segment_unique x.1 y.1 rfl
    rw [if_neg h'] at y
    obtain ⟨_,_,p,q,r,_⟩ := x
    obtain ⟨_,_,p',q',r',_⟩ := y
    cases p.unique p'
    cases segment_unique q q' rfl
    exact ConnFree.ARM64.unique r.ran r'.ran

theorem Execution.unique {a b : Report} (x : Execution c s a t) (y : Execution c s b u) : t = u := by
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


end Libp2p.OnDialFailed.ARM64
