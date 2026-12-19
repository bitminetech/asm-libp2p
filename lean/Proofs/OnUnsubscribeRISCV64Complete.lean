import Proofs.OnUnsubscribeRISCV64Search
import Proofs.OnUnsubscribeRISCV64Restore
import Proofs.OnUnsubscribeRISCV64AnnounceCall
import Proofs.OnUnsubscribeRISCV64Retain
import Proofs.OnUnsubscribeRISCV64Release
import Proofs.OnUnsubscribeRISCV64Loop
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

theorem finishTopic (e : Boundary c p s) (yes : active c.a.q i)
    (h : AnnounceDone c p s t i) :
    ∃ u, Segment c.base c.caller t (finalEvents c i (decide (release c.a i (view p t)))) u ∧
      At c p s u (c.base+428) ∧ tidy c.a i (published c p s i) (project c.a (view p u)) := by
  by_cases b : release c.a i (view p t)
  · rw [finalEvents,decide_eq_true b,if_pos rfl]
    exact releaseTopic e h yes b
  · rw [finalEvents,decide_eq_false b,if_neg (by decide)]
    exact retainTopic e h yes b

theorem depart (e : Boundary c p s) (env : Environment c p s)
    (yes : active c.a.q i) (h : Selected c p s t i) :
    ∃ u tr, ActiveRun c p i t u tr ∧ At c p s u (c.base+428) ∧
      (result c p s).2 (project c.a (view p u)) ∧ TidyInput c p s tr := by
  obtain ⟨a,first,start⟩ := prepare e h yes
  obtain ⟨b,xs,loop,last⟩ := traverse e env yes _ (Nat.zero_add _) start
  obtain ⟨d,setup,site⟩ := invokeAnnounce e last
  obtain ⟨v,ys,send,out⟩ := announceCall e env site yes
  obtain ⟨u,done,after,prior⟩ := finishTopic e yes out
  refine ⟨u,some (xs,ys,decide (release c.a i (view p v))),
    ⟨a,b,d,v,xs,ys,first,loop,setup,send,done,rfl⟩,after,?_,?_⟩
  · simp only [result,reference,yes.1,yes.2,if_true,Option.getD_some]
    exact prior
  · intro x y f eq
    cases eq
    exact ⟨i,_,yes,out.prior,rfl⟩

theorem closing (e : Boundary c p s) (env : Environment c p s)
    (h : LocatedRow c p s t (OnUnsubscribe.target c.a.q)) :
    ∃ u tr, Ending c p t u tr ∧ At c p s u (c.base+428) ∧
      (result c p s).2 (project c.a (view p u)) ∧ TidyInput c p s tr := by
  cases hit : OnUnsubscribe.target c.a.q with
  | none =>
    rw [hit] at h
    refine ⟨t,none,by rw [Ending,hit];exact ⟨rfl,rfl⟩,h.toAt,?_,by intro x y f e;cases e⟩
    simp only [result,reference,hit]
    exact h.untouched.projectEq
  | some i =>
    rw [hit] at h
    by_cases test : subscribed (c.a.q.topic i)
    · obtain ⟨a,left,selected⟩ := choose e h hit test
      obtain ⟨u,tr,run,after,value,input⟩ := depart e env ⟨hit,test⟩ selected
      refine ⟨u,tr,?_,after,value,input⟩
      rw [Ending,hit]
      exact ⟨a,left,by rw [if_pos test];exact run⟩
    · obtain ⟨a,left,out⟩ := inactive e h hit test
      refine ⟨a,none,?_,out.toAt,?_,by intro x y f e;cases e⟩
      · rw [Ending,hit]
        exact ⟨a,left,by rw [if_neg test];exact ⟨rfl,rfl⟩⟩
      · simp only [result,reference,hit,test,if_false]
        exact out.untouched.projectEq

theorem verified (entry : Entry c p s) :
    ∃ tr u, Execution c p s tr u ∧ Good c p s u ∧ TidyInput c p s tr := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,lead,init⟩ := enter e
  obtain ⟨b,lookup,found⟩ := search e init
  obtain ⟨d,tr,last,ready,value,input⟩ := closing e env found
  obtain ⟨u,exitRun,abi,zero,foot,mem⟩ := finish e ready
  refine ⟨tr,u,⟨a,b,d,lead,lookup,last,exitRun⟩,⟨⟨zero,?_⟩,abi,foot⟩,input⟩
  change (result c p s).2 (project c.a (view p u))
  rw [mem]
  exact value

end Libp2p.OnUnsubscribe.RISCV64
