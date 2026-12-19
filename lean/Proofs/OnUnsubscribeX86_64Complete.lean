import Proofs.OnUnsubscribeX86_64Search
import Proofs.OnUnsubscribeX86_64Restore
import Proofs.OnUnsubscribeX86_64AnnounceCall
import Proofs.OnUnsubscribeX86_64Retain
import Proofs.OnUnsubscribeX86_64Release
import Proofs.OnUnsubscribeX86_64Loop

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

theorem finishTopic (e : Boundary rights c s) (yes : active c.a.q i)
    (h : AnnounceDone c s t i) :
    ∃ u, Segment rights c.base t (finalEvents c i (decide (release c.a i (view t.mem)))) u ∧
      At c s u (c.base+434) ∧ tidy c.a i (published c s i) (project c.a (view u.mem)) := by
  by_cases b : release c.a i (view t.mem)
  · rw [finalEvents,decide_eq_true b,if_pos rfl]
    exact releaseTopic e h yes b
  · rw [finalEvents,decide_eq_false b,if_neg (by decide)]
    exact retainTopic e h yes b

theorem depart (e : Boundary rights c s) (env : Environment rights c s)
    (yes : active c.a.q i) (h : Selected c s t i) :
    ∃ u tr, ActiveRun rights c i t u tr ∧ At c s u (c.base+434) ∧
      (result c s).2 (project c.a (view u.mem)) ∧ TidyInput c s tr := by
  obtain ⟨a,first,start⟩ := prepare e h yes
  obtain ⟨b,xs,loop,last⟩ := traverse e env yes _ (Nat.zero_add _) start
  obtain ⟨d,setup,site⟩ := invokeAnnounce e last
  obtain ⟨v,ys,send,out⟩ := announceCall e env site yes
  obtain ⟨u,done,after,prior⟩ := finishTopic e yes out
  refine ⟨u,some (xs,ys,decide (release c.a i (view v.mem))),
    ⟨a,b,d,v,xs,ys,first,loop,setup,send,done,rfl⟩,after,?_,?_⟩
  · simp only [result,reference,yes.1,yes.2,if_true,Option.getD_some]
    exact prior
  · intro x y f eq
    cases eq
    exact ⟨i,_,yes,out.prior,rfl⟩

theorem closing (e : Boundary rights c s) (env : Environment rights c s)
    (h : LocatedRow c s t (OnUnsubscribe.target c.a.q)) :
    ∃ u tr, Ending rights c t u tr ∧ At c s u (c.base+434) ∧
      (result c s).2 (project c.a (view u.mem)) ∧ TidyInput c s tr := by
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

theorem verified (entry : Entry rights c s) :
    ∃ tr u, Execution rights c s tr u ∧ Good c s u ∧ TidyInput c s tr := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,lead,init⟩ := enter e
  obtain ⟨b,lookup,found⟩ := search e init
  obtain ⟨d,tr,last,ready,value,input⟩ := closing e env found
  obtain ⟨u,exitRun,abi,zero,foot,mem⟩ := finish e ready
  refine ⟨tr,u,⟨a,b,d,lead,lookup,last,exitRun⟩,⟨⟨zero,?_⟩,abi,foot⟩,input⟩
  change (result c s).2 (project c.a (view u.mem))
  rw [mem]
  exact value

end Libp2p.OnUnsubscribe.X86_64
