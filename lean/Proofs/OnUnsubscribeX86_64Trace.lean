import Requirements.OnUnsubscribeX86_64Equal
import Proofs.OnUnsubscribeX86_64Unique

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

variable {v a b : Cpu} {lft rgt : Report}

theorem publicRelease (same : SamePublic c s t)
    {xs ys : List RowTrace} {f g : AnnounceTrace} {l k : Bool}
    (left : TidyInput c s (some (xs,f,l))) (right : TidyInput c t (some (ys,g,k))) :
    l = k := by
  obtain ⟨a,m,ha,first,rfl⟩ := left _ _ _ rfl
  obtain ⟨b,n,hb,second,rfl⟩ := right _ _ _ rfl
  obtain rfl := Option.some.inj (ha.1.symm.trans hb.1)
  have eq := same a ha m n first second
  simp only [retention,Prod.mk.injEq] at eq
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,release,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]

theorem Ending.traceEq (same : SamePublic c s t)
    (left : TidyInput c s lft) (right : TidyInput c t rgt)
    (x : Ending rights c a u lft) (y : Ending rights c b v rgt) : lft = rgt := by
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
  intro rights c s t a b same
  obtain ⟨xs,u,first,_,h⟩ := verified a
  obtain ⟨ys,v,second,_,g⟩ := verified b
  have eq : xs = ys := by
    obtain ⟨_,_,_,_,_,l,_⟩ := first
    obtain ⟨_,_,_,_,_,k,_⟩ := second
    exact Ending.traceEq same h g l k
  subst ys
  exact ⟨xs,u,v,first,second⟩

end Libp2p.OnUnsubscribe.X86_64
