import Proofs.ConnCloseRISCV64Complete
noncomputable section

namespace Libp2p.ConnClose.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem layout (i : Fin 39) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 39, a = siteAt i := by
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




theorem HandleRun.unique (x : HandleRun c p s t) (y : HandleRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := ConnHandle.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem SendRun.unique (x : SendRun c p s t) (y : SendRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := ConnSendClose.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem RouteRun.unique {a b : Report} (x : RouteRun c p s a t) (y : RouteRun c p s b u) : t = u := by
  unfold RouteRun at x y
  by_cases live : active c.a.q
  · rw [if_pos live] at x y
    obtain ⟨⟨⟨_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩,_,f,g,h,j,k,l,_⟩ := x
    obtain ⟨⟨⟨_,_,_⟩,⟨_,_⟩,⟨_,_⟩⟩,_,f',g',h',j',k',l',_⟩ := y
    dsimp only at f g h j k l f' g' h' j' k' l'
    cases segment_unique f f' rfl
    cases g.ran.unique g'.ran
    cases segment_unique h h' rfl
    cases j.unique j'
    cases segment_unique k k' rfl
    exact l.unique l'
  rw [if_neg live] at x y
  exact x.2.symm.trans y.2

theorem Execution.unique {a b : Report} (x : Execution c p s a t) (y : Execution c p s b u) : t = u := by
  obtain ⟨_,_,l,r,last⟩ := x
  obtain ⟨_,_,l',r',last'⟩ := y
  cases segment_unique l l' rfl
  cases r.unique r'
  exact segment_unique last last' rfl


end Libp2p.ConnClose.RISCV64
