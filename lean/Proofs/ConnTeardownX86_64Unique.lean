import Proofs.ConnTeardownX86_64Complete

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem KillRun.unique {w : StreamKill.Request} (x : KillRun rights c w s t) (y : KillRun rights c w s u) : t = u := by
  have term : StreamKill.X86_64.TerminationClaim := StreamKill.X86_64.equal.termination
  obtain ⟨_,_,det,_⟩ := term _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem RestartRun.unique (x : RestartRun rights c s t) (y : RestartRun rights c s u) : t = u := by
  have term : GossipPeerUp.X86_64.TerminationClaim := GossipPeerUp.X86_64.equal.termination
  obtain ⟨_,_,det,_⟩ := term _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FreeRun.unique (x : FreeRun rights c s t) (y : FreeRun rights c s u) : t = u := by
  have term : HeapFree.X86_64.TerminationClaim := HeapFree.X86_64.equal.termination
  obtain ⟨_,_,_,_,det⟩ := term _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem ActionRun.unique (x : ActionRun rights c s t) (y : ActionRun rights c s u) : t = u := by
  have term : ActionReserve.X86_64.TerminationClaim := ActionReserve.X86_64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem SearchRun.unique (x : SearchRun rights c s t) (y : SearchRun rights c s u) : t = u := by
  have term : PeerOther.X86_64.TerminationClaim := PeerOther.X86_64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem DepartRun.unique (x : DepartRun rights c s t) (y : DepartRun rights c s u) : t = u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,det⟩ := PeerDown.X86_64.verified x.entry
  obtain ⟨_,_,_,a,_⟩ := x.run
  obtain ⟨_,_,_,b,_⟩ := y.run
  exact (det _ _ _ _ a).trans (det _ _ _ _ b).symm


variable {xs ys : RouteLog}

theorem StreamsRun.unique {rs : List StreamKill.Request}
    (x : StreamsRun rights c rs s t xs) (y : StreamsRun rights c rs s u ys) : t = u := by
  induction rs generalizing s xs ys with
  | nil =>
    rw [StreamsRun] at x y
    exact segment_unique x.1 y.1 rfl
  | cons w ws ih =>
    rw [StreamsRun] at x y
    obtain ⟨_,_,_,_,a,b,d,f,_⟩ := x
    obtain ⟨_,_,_,_,j,k,l,o,_⟩ := y
    cases segment_unique a j rfl
    cases b.unique k
    cases segment_unique d l rfl
    exact ih f o

theorem DialRun.unique {m n : Option Checkpoint}
    (x : DialRun rights c s t m) (y : DialRun rights c s u n) : t = u := by
  unfold DialRun at x y
  split at x <;> rename_i h
  · rw [if_pos h] at y
    obtain ⟨_,_,a,b,d,_⟩ := x
    obtain ⟨_,_,j,k,l,_⟩ := y
    cases segment_unique a j rfl
    cases b.unique k
    exact segment_unique d l rfl
  · rw [if_neg h] at y
    exact segment_unique x.1 y.1 rfl

theorem MatchedRun.unique (x : MatchedRun rights c s t xs) (y : MatchedRun rights c s u ys) : t = u := by
  obtain ⟨_,_,_,_,a,b,_,d⟩ := x
  obtain ⟨_,_,_,_,j,k,_,l⟩ := y
  cases segment_unique a j rfl
  cases b.unique k
  split at d <;> rename_i h
  · rw [if_pos h] at l
    cases segment_unique d.1 l.1 rfl
    cases d.2.1.unique l.2.1
    exact segment_unique d.2.2 l.2.2 rfl
  · rw [if_neg h] at l
    cases segment_unique d.1 l.1 rfl
    cases d.2.1.unique l.2.1
    exact segment_unique d.2.2 l.2.2 rfl

theorem RouteRun.unique (x : RouteRun rights c s t xs) (y : RouteRun rights c s u ys) : t = u := by
  obtain ⟨_,a,b⟩ := x
  obtain ⟨_,j,k⟩ := y
  cases segment_unique a j rfl
  split at b <;> rename_i h
  · rw [if_pos h] at k
    obtain ⟨_,p1,_⟩ := b
    obtain ⟨_,p2,_⟩ := k
    exact p1.unique p2
  rw [if_neg h] at k
  obtain ⟨_,d,f⟩ := b
  obtain ⟨_,l,o⟩ := k
  cases segment_unique d l rfl
  split at f <;> rename_i g
  · rw [if_pos g] at o
    exact segment_unique f.1 o.1 rfl
  rw [if_neg g] at o
  exact f.unique o

theorem ClearRun.unique {a b : Checkpoint} (x : ClearRun rights c s t a) (y : ClearRun rights c s u b) : t = u := by
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  unfold ClearRun at x y
  dsimp only at x y
  cases segment_unique x.1 y.1 rfl
  cases x.2.1.unique y.2.1
  exact segment_unique x.2.2 y.2.2 rfl

theorem Execution.unique {a b : Report} (x : Execution rights c s a t) (y : Execution rights c s b u) : t = u := by
  obtain ⟨_,_,_,_,ax,bx,dx,fx,ux⟩ := x
  obtain ⟨_,_,_,_,ay,by',dy,fy,uy⟩ := y
  cases segment_unique ax ay rfl
  cases bx.unique by'
  cases dx.unique dy
  cases fx.unique fy
  exact segment_unique ux uy rfl

end Libp2p.ConnTeardown.X86_64
