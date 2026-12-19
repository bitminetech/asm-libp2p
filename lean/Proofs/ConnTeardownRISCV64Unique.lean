import Proofs.ConnTeardownRISCV64Complete
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem layout (i : Fin 213) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 213, a = siteAt i := by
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




theorem KillRun.unique {w : StreamKill.Request} (x : KillRun c p w s t) (y : KillRun c p w s u) : t = u := by
  have term : StreamKill.RISCV64.TerminationClaim := StreamKill.RISCV64.equal.termination
  obtain ⟨_,_,_,det⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem RestartRun.unique (x : RestartRun c p s t) (y : RestartRun c p s u) : t = u := by
  have term : GossipPeerUp.RISCV64.TerminationClaim := GossipPeerUp.RISCV64.equal.termination
  obtain ⟨_,_,_,det⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FreeRun.unique (x : FreeRun c p s t) (y : FreeRun c p s u) : t = u := by
  have term : HeapFree.RISCV64.TerminationClaim := HeapFree.RISCV64.equal.termination
  obtain ⟨_,_,_,_,det⟩ := term _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem ActionRun.unique (x : ActionRun c p s t) (y : ActionRun c p s u) : t = u := by
  have term : ActionReserve.RISCV64.TerminationClaim := ActionReserve.RISCV64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem SearchRun.unique (x : SearchRun c p s t) (y : SearchRun c p s u) : t = u := by
  have term : PeerOther.RISCV64.TerminationClaim := PeerOther.RISCV64.equal.termination
  obtain ⟨_,_,_,det,_⟩ := term _ _ _ _ _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem DepartRun.unique (x : DepartRun c p s t) (y : DepartRun c p s u) : t = u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,det⟩ := PeerDown.RISCV64.verified x.entry
  obtain ⟨_,_,_,a,_⟩ := x.run
  obtain ⟨_,_,_,b,_⟩ := y.run
  exact (det _ _ _ _ a).trans (det _ _ _ _ b).symm


variable {xs ys : RouteLog}

theorem StreamsRun.unique {rs : List StreamKill.Request}
    (x : StreamsRun c p rs s t xs) (y : StreamsRun c p rs s u ys) : t = u := by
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
    (x : DialRun c p s t m) (y : DialRun c p s u n) : t = u := by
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

theorem MatchedRun.unique (x : MatchedRun c p s t xs) (y : MatchedRun c p s u ys) : t = u := by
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

theorem RouteRun.unique (x : RouteRun c p s t xs) (y : RouteRun c p s u ys) : t = u := by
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

theorem ClearRun.unique {a b : Checkpoint} (x : ClearRun c p s t a) (y : ClearRun c p s u b) : t = u := by
  rcases a with ⟨_,_⟩
  rcases b with ⟨_,_⟩
  unfold ClearRun at x y
  dsimp only at x y
  cases segment_unique x.1 y.1 rfl
  cases x.2.1.unique y.2.1
  exact segment_unique x.2.2 y.2.2 rfl

theorem Execution.unique {a b : Report} (x : Execution c p s a t) (y : Execution c p s b u) : t = u := by
  obtain ⟨_,_,_,_,ax,bx,dx,fx,ux⟩ := x
  obtain ⟨_,_,_,_,ay,by',dy,fy,uy⟩ := y
  cases segment_unique ax ay rfl
  cases bx.unique by'
  cases dx.unique dy
  cases fx.unique fy
  exact segment_unique ux uy rfl

end Libp2p.ConnTeardown.RISCV64
