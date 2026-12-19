import Proofs.OnDisconnectRISCV64Complete
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem layout (i : Fin 44) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 44, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := by bv_omega

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := locate ha
  obtain ⟨j,rfl⟩ := locate hb
  rw [layout,layout] at eq
  have hx := cancelAdd (Option.some.inj eq)
  have n := congrArg BitVec.toNat hx
  simp only [word,BitVec.toNat_ofNat] at n
  exact congrArg siteAt (Fin.ext (by omega))


theorem segment_unique {base stop : Word} {xs ys : List Observation}
    (one : Segment base stop s xs t) (two : Segment base stop s ys u) (len : xs.length = ys.length) : t = u := by
  induction one generalizing u ys with
  | done => cases two <;> simp_all
  | next a _ inside pc _ _ retire _ ih =>
    cases two with
    | done => simp at len
    | next b _ inside' pc' _ _ retire' rest =>
      cases distinct inside inside' _ (pc.symm.trans pc')
      cases (EStateM.Result.ok.inj (retire.symm.trans retire')).2
      exact ih rest (Nat.succ.inj len)




theorem SearchRun.unique (x : SearchRun c p s t) (y : SearchRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := Peer.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem OtherRun.unique {r : Round} (x : OtherRun c p r s t) (y : OtherRun c p r s u) : t = u := by
  have term : PeerOther.RISCV64.TerminationClaim := PeerOther.RISCV64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm


theorem Iteration.unique {r : Round} {last : Bool} {a b : Record}
    (x : Iteration c p r last s a t) (y : Iteration c p r last s b u) : t = u := by
  obtain ⟨_,_,_,l,m,n,o,p1⟩ := x
  obtain ⟨_,_,_,l',m',n',o',p2⟩ := y
  have same := segment_unique l l' rfl
  rw [← same] at m'
  cases m.unique m'
  cases segment_unique n n' rfl
  cases o.ran.unique o'.ran
  exact segment_unique p1 p2 rfl

theorem loopUnique {rs : List Round} {a b : List Record}
    (x : Loop c p rs s a t) (y : Loop c p rs s b u) : t = u := by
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

theorem Execution.unique {a b : Report} (x : Execution c p s a t) (y : Execution c p s b u) :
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

end Libp2p.OnDisconnect.RISCV64
