import Requirements.OnUnsubscribeRISCV64Equal
import Proofs.OnUnsubscribeRISCV64Unique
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

variable {v a b : Machine} {lft rgt : Report} {q : Mapping}

theorem publicRelease (same : SamePublic c p q s t)
    {xs ys : List RowTrace} {f g : AnnounceTrace} {l k : Bool}
    (left : TidyInput c p s (some (xs,f,l))) (right : TidyInput c q t (some (ys,g,k))) :
    l = k := by
  obtain ⟨a,m,ha,first,rfl⟩ := left _ _ _ rfl
  obtain ⟨b,n,hb,second,rfl⟩ := right _ _ _ rfl
  obtain rfl := Option.some.inj (ha.1.symm.trans hb.1)
  have eq := same a ha m n first second
  simp only [retention,Prod.mk.injEq] at eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,release,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]

theorem Ending.traceEq (same : SamePublic c p q s t)
    (left : TidyInput c p s lft) (right : TidyInput c q t rgt)
    (x : Ending c p a u lft) (y : Ending c q b v rgt) : lft = rgt := by
  unfold Ending at x y
  cases hit : OnUnsubscribe.target c.a.q <;> rw [hit] at x y
  · exact x.2.trans y.2.symm
  · obtain ⟨_,_,h⟩ := x
    obtain ⟨_,_,g⟩ := y
    split at h <;> rename_i test
    · rw [if_pos test] at g
      obtain ⟨_,_,_,_,_,_,_,a,_,b,_,rfl⟩ := h
      obtain ⟨_,_,_,_,_,_,_,d,_,e,_,rfl⟩ := g
      exact congrArg some (Prod.ext (a.traceEq d) (Prod.ext (b.traceEq e) (publicRelease same left right)))
    · rw [if_neg test] at g
      exact h.2.trans g.2.symm

theorem publicTrace : PublicTraceClaim := by
  intro c p q s t a b same
  obtain ⟨xs,u,first,_,h⟩ := verified a
  obtain ⟨ys,v,second,_,g⟩ := verified b
  have eq : xs = ys := by
    obtain ⟨_,_,_,_,_,l,_⟩ := first
    obtain ⟨_,_,_,_,_,k,_⟩ := second
    exact Ending.traceEq same h g l k
  subst ys
  exact ⟨xs,u,v,first,second⟩

end Libp2p.OnUnsubscribe.RISCV64
