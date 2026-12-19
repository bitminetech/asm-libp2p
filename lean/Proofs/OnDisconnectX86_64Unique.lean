import Proofs.OnDisconnectX86_64Complete

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem SearchRun.unique (x : SearchRun c s t) (y : SearchRun c s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := Peer.X86_64.equal.termination _ _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem OtherRun.unique {r : Round} (x : OtherRun rights c r s t) (y : OtherRun rights c r s u) : t = u := by
  have term : PeerOther.X86_64.TerminationClaim := PeerOther.X86_64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm


theorem Iteration.unique {r : Round} {last : Bool} {a b : Record}
    (x : Iteration rights c r last s a t) (y : Iteration rights c r last s b u) : t = u := by
  obtain ⟨_,_,_,l,m,n,o,p1⟩ := x
  obtain ⟨_,_,_,l',m',n',o',p2⟩ := y
  have same := segment_unique l l' rfl
  rw [← same] at m'
  cases m.unique m'
  cases segment_unique n n' rfl
  cases o.ran.unique o'.ran
  exact segment_unique p1 p2 rfl

theorem loopUnique {rs : List Round} {a b : List Record}
    (x : Loop rights c rs s a t) (y : Loop rights c rs s b u) : t = u := by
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

theorem Execution.unique {a b : Report} (x : Execution rights c s a t) (y : Execution rights c s b u) :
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

end Libp2p.OnDisconnect.X86_64
