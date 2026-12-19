import Proofs.ConnTeardownARM64Complete

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false



private theorem uniqueShellEvent {b : Word} {xs ys : List ShellEvent.ARM64.Observation}
    (x : ShellEvent.ARM64.ObservedRun b s xs t) (y : ShellEvent.ARM64.ObservedRun b s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction x generalizing u ys with
  | done => cases y <;> simp_all
  | next one rest ih =>
    cases y with
    | done => simp at len
    | next two tail =>
      cases one with
      | retire j _ fetch _ =>
        cases two with
        | retire k _ fetch' _ =>
          have same := Option.some.inj (fetch.symm.trans fetch')
          rw [← same] at tail
          exact ih tail (Nat.succ.inj len)


private theorem uniquePeerOther {b : Word} {xs ys : List PeerOther.ARM64.Observation}
    (x : PeerOther.ARM64.ObservedRun b s xs t) (y : PeerOther.ARM64.ObservedRun b s ys u)
    (len : xs.length = ys.length) : t = u := by
  induction x generalizing u ys with
  | done => cases y <;> simp_all
  | next one rest ih =>
    cases y with
    | done => simp at len
    | next two tail =>
      cases one with
      | retire j _ fetch _ =>
        cases two with
        | retire k _ fetch' _ =>
          have same := Option.some.inj (fetch.symm.trans fetch')
          rw [← same] at tail
          exact ih tail (Nat.succ.inj len)

theorem KillRun.unique {w : StreamKill.Request} (x : KillRun c w s t) (y : KillRun c w s u) : t = u := by
  have term : StreamKill.ARM64.TerminationClaim := StreamKill.ARM64.equal.termination
  obtain ⟨_,_,det,_⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem RestartRun.unique (x : RestartRun c s t) (y : RestartRun c s u) : t = u := by
  have term : GossipPeerUp.ARM64.TerminationClaim := GossipPeerUp.ARM64.equal.termination
  obtain ⟨_,_,det,_⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FreeRun.unique (x : FreeRun c s t) (y : FreeRun c s u) : t = u := by
  have term : HeapFree.ARM64.TerminationClaim := HeapFree.ARM64.equal.termination
  obtain ⟨_,_,_,_,det⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem ActionRun.unique (x : ActionRun c s t) (y : ActionRun c s u) : t = u := by
  exact uniqueShellEvent x.ran y.ran rfl

theorem SearchRun.unique (x : SearchRun c s t) (y : SearchRun c s u) : t = u := by
  exact uniquePeerOther x.ran y.ran rfl

theorem DepartRun.unique (x : DepartRun c s t) (y : DepartRun c s u) : t = u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,det⟩ := PeerDown.ARM64.verified x.entry
  obtain ⟨_,_,_,a,_⟩ := x.run
  obtain ⟨_,_,_,b,_⟩ := y.run
  exact (det _ _ _ _ a).trans (det _ _ _ _ b).symm


variable {xs ys : RouteLog}

theorem StreamsRun.unique {rs : List StreamKill.Request}
    (x : StreamsRun c rs s t xs) (y : StreamsRun c rs s u ys) : t = u := by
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
    (x : DialRun c s t m) (y : DialRun c s u n) : t = u := by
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

theorem MatchedRun.unique (x : MatchedRun c s t xs) (y : MatchedRun c s u ys) : t = u := by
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

theorem RouteRun.unique (x : RouteRun c s t xs) (y : RouteRun c s u ys) : t = u := by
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

theorem ClearRun.unique {a b : Checkpoint} (x : ClearRun c s t a) (y : ClearRun c s u b) : t = u := by
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  unfold ClearRun at x y
  dsimp only at x y
  cases segment_unique x.1 y.1 rfl
  cases x.2.1.unique y.2.1
  exact segment_unique x.2.2 y.2.2 rfl

theorem Execution.unique {a b : Report} (x : Execution c s a t) (y : Execution c s b u) : t = u := by
  obtain ⟨_,_,_,_,ax,bx,dx,fx,ux⟩ := x
  obtain ⟨_,_,_,_,ay,by',dy,fy,uy⟩ := y
  cases segment_unique ax ay rfl
  cases bx.unique by'
  cases dx.unique dy
  cases fx.unique fy
  exact segment_unique ux uy rfl

end Libp2p.ConnTeardown.ARM64
