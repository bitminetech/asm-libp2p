import Proofs.OnUnsubscribeRISCV64Complete
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

variable {v : Machine} {q : Mapping}

theorem layout (i : Fin 111) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 111, a = siteAt i := by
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




variable {l r : LeaveTrace}

theorem LeaveRun.unique (x : LeaveRun c p i j s t l)
    (y : LeaveRun c p i j s u r) : t = u := by
  obtain ⟨_,_,_,_,_,ok⟩ := MeshRemove.RISCV64.checked x.entry
  exact (ok.unique _ _ _ _ x.ran).2.2.2.trans (ok.unique _ _ _ _ y.ran).2.2.2.symm

theorem LeaveRun.traceEq (x : LeaveRun c p i j s t l)
    (y : LeaveRun c q i j u v r) : l = r := by
  obtain ⟨_,_,_,all⟩ := MeshRemove.RISCV64.verified (c.leave i j)
  obtain ⟨_,left⟩ := all x.entry
  obtain ⟨_,right⟩ := all y.entry
  obtain ⟨a,b,d,_⟩ := left.unique _ _ _ _ x.ran
  obtain ⟨f,g,h,_⟩ := right.unique _ _ _ _ y.ran
  exact Prod.ext (a.trans f.symm) (Prod.ext (b.trans g.symm) (d.trans h.symm))

theorem PruneRun.traceEq {xs ys : PruneTrace} (x : PruneRun c p j s t xs)
    (y : PruneRun c q j u v ys) : xs = ys := by
  rw [x.events,y.events]

theorem AnnounceRun.traceEq {xs ys : AnnounceTrace} (x : AnnounceRun c p i s t xs)
    (y : AnnounceRun c q i u v ys) : xs = ys := by
  rw [x.events,y.events]

theorem Departure.unique {xs ys : RowTrace} (x : Departure c p i j s t xs)
    (y : Departure c p i j s u ys) : t = u := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨_,_,_,_,_,_,a,b,d,e,f,_⟩ := x
    obtain ⟨_,_,_,_,_,_,g,h,k,m,n,_⟩ := y
    cases segment_unique a g rfl
    cases PruneTo.RISCV64.unique b.ran h.ran
    cases segment_unique d k rfl
    cases e.unique m
    exact segment_unique f n rfl
  · rw [if_neg cond] at y
    exact x.1.trans y.1.symm

theorem Departure.traceEq {xs ys : RowTrace} (x : Departure c p i j s t xs)
    (y : Departure c q i j u v ys) : xs = ys := by
  unfold Departure at x y
  split at x <;> rename_i cond
  · rw [if_pos cond] at y
    obtain ⟨_,_,_,_,_,_,_,b,_,e,_,rfl⟩ := x
    obtain ⟨_,_,_,_,_,_,_,h,_,m,_,rfl⟩ := y
    rw [b.traceEq h,e.traceEq m]
  · rw [if_neg cond] at y
    exact x.2.trans y.2.symm

variable {n : Nat} {xs ys : List RowTrace}

theorem PeersRun.unique (x : PeersRun c p i n j s t xs)
    (y : PeersRun c p i n j s u ys) : t = u := by
  induction n generalizing j s xs ys with
  | zero =>
    rw [PeersRun] at x y
    exact segment_unique x.1 y.1 rfl
  | succ n ih =>
    rw [PeersRun] at x y
    obtain ⟨_,_,_,_,_,a,b,d,e,_⟩ := x
    obtain ⟨_,_,_,_,_,f,g,h,k,_⟩ := y
    cases segment_unique a f rfl
    cases b.unique g
    cases segment_unique d h rfl
    exact ih e k

theorem PeersRun.traceEq (x : PeersRun c p i n j s t xs)
    (y : PeersRun c q i n j u v ys) : xs = ys := by
  induction n generalizing j s u xs ys with
  | zero =>
    rw [PeersRun] at x y
    exact x.2.trans y.2.symm
  | succ n ih =>
    rw [PeersRun] at x y
    obtain ⟨_,_,_,_,_,_,b,_,e,rfl⟩ := x
    obtain ⟨_,_,_,_,_,_,g,_,k,rfl⟩ := y
    rw [b.traceEq g,ih e k]

variable {lft rgt : Report}

theorem ActiveRun.unique (x : ActiveRun c p i s t lft)
    (y : ActiveRun c p i s u rgt) : t = u := by
  obtain ⟨_,_,_,_,_,_,a,b,d,e,f,_⟩ := x
  obtain ⟨_,_,_,_,_,_,g,h,k,m,n,_⟩ := y
  cases segment_unique a g rfl
  cases b.unique h
  cases segment_unique d k rfl
  cases GSAnnounce.RISCV64.unique e.ran m.ran
  exact segment_unique f n rfl

theorem Ending.unique (x : Ending c p s t lft) (y : Ending c p s u rgt) : t = u := by
  unfold Ending at x y
  cases hit : OnUnsubscribe.target c.a.q <;> rw [hit] at x y
  · exact x.1.trans y.1.symm
  · obtain ⟨_,a,b⟩ := x
    obtain ⟨_,d,e⟩ := y
    cases segment_unique a d rfl
    split at b <;> rename_i choice
    · rw [if_pos choice] at e
      exact b.unique e
    · rw [if_neg choice] at e
      exact b.1.trans e.1.symm

theorem Execution.unique (x : Execution c p s lft t) (y : Execution c p s rgt u) : t = u := by
  obtain ⟨_,_,_,a,b,d,e⟩ := x
  obtain ⟨_,_,_,f,g,h,k⟩ := y
  cases segment_unique a f rfl
  cases segment_unique b g rfl
  cases d.unique h
  exact segment_unique e k rfl

end Libp2p.OnUnsubscribe.RISCV64
