import Proofs.MplexFrameRISCV64Complete
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem layout (i : Fin 188) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 188, a = siteAt i := by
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





theorem FindRun.unique (x : FindRun c p s t) (y : FindRun c p s u) : t = u := by
  obtain ⟨_,_,_,det,_⟩ := MuxFind.RISCV64.equal.termination _ _ _ _ _ _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem IndexRun.unique (x : IndexRun c p s t) (y : IndexRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := StreamIndex.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem ResetRun.unique (x : ResetRun c p s t) (y : ResetRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := MuxRst.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ _ x.ran).1.trans (det _ _ y.ran).1.symm

theorem CreateRun.unique (x : CreateRun c p s t) (y : CreateRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := StreamNew.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem FinishRun.unique (x : FinishRun c p s t) (y : FinishRun c p s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := MuxEndFrame.RISCV64.equal.termination _ _ _ x.entry
  exact (det _ x.ran).trans (det _ y.ran).symm

theorem Piece.unique {k : Stage} {a b : Nested}
    (x : Piece c p s t a k) (y : Piece c p s u b k) : t = u := by
  cases k with
  | code => exact segment_unique x.2 y.2 rfl
  | find => exact FindRun.unique x.2 y.2
  | create => exact CreateRun.unique x.2 y.2
  | resolve => exact IndexRun.unique x.2 y.2
  | reset => exact ResetRun.unique x.2 y.2
  | closeFrame => exact FinishRun.unique x.2 y.2
  | fail =>
    obtain ⟨_,_,a'⟩ := x
    obtain ⟨_,_,b'⟩ := y
    exact a'.ran.unique b'.ran

theorem Path.unique {ks : List Stage} {a b : Report}
    (x : Path c p s ks a t) (y : Path c p s ks b u) : t = u := by
  induction x generalizing b u with
  | done => cases y;rfl
  | next p _ ih =>
    cases y with
    | next q rest =>
      cases p.unique q
      exact ih rest

theorem Execution.unique {a b : Report}
    (x : Execution c p s a t) (y : Execution c p s b u) : t = u := Path.unique x y

end Libp2p.MplexFrame.RISCV64
