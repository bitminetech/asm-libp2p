import Proofs.OnDisconnectARM64Complete

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem SearchRun.unique (x : SearchRun c s t) (y : SearchRun c s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := Peer.ARM64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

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

theorem OtherRun.unique {r : Round} (x : OtherRun c r s t) (y : OtherRun c r s u) : t = u := by
  exact uniquePeerOther x.ran y.ran rfl


theorem Iteration.unique {r : Round} {last : Bool} {a b : Record}
    (x : Iteration c r last s a t) (y : Iteration c r last s b u) : t = u := by
  obtain ⟨_,_,_,l,m,n,o,p1⟩ := x
  obtain ⟨_,_,_,l',m',n',o',p2⟩ := y
  have same := segment_unique l l' rfl
  rw [← same] at m'
  cases m.unique m'
  cases segment_unique n n' rfl
  cases o.ran.unique o'.ran
  exact segment_unique p1 p2 rfl

theorem loopUnique {rs : List Round} {a b : List Record}
    (x : Loop c rs s a t) (y : Loop c rs s b u) : t = u := by
  induction rs generalizing a b s with
  | nil =>
    cases a with
    | nil => simp [Loop] at x
    | cons w ws =>
      cases ws with
      | cons => simp [Loop] at x
      | nil =>
        cases b with
        | nil => simp [Loop] at y
        | cons z zs =>
          cases zs with
          | cons => simp [Loop] at y
          | nil =>
            rw [Loop] at x y
            exact x.unique y
  | cons r rs ih =>
    cases a with
    | nil => simp [Loop] at x
    | cons w ws =>
      cases b with
      | nil => simp [Loop] at y
      | cons z zs =>
        rw [Loop] at x y
        obtain ⟨_,l,ls⟩ := x
        obtain ⟨_,m,ms⟩ := y
        cases l.unique m
        exact ih ls ms

theorem Execution.unique {a b : Report} (x : Execution c s a t) (y : Execution c s b u) :
    t = u := by
  obtain ⟨_,_,v,l,m,n,o,p1⟩ := x
  obtain ⟨_,_,w,l',m',n',o',p2⟩ := y
  have same := segment_unique l l' rfl
  rw [← same] at m'
  cases m.unique m'
  cases segment_unique n n' rfl
  have eq : v = w := by
    unfold Body at o o'
    split at o <;> rename_i cond
    · rw [if_pos cond] at o'
      exact o.2.trans o'.2.symm
    · rw [if_neg cond] at o'
      obtain ⟨_,f,h⟩ := o
      obtain ⟨_,g,k⟩ := o'
      cases segment_unique f g rfl
      exact loopUnique h k
  cases eq
  exact segment_unique p1 p2 rfl

end Libp2p.OnDisconnect.ARM64
