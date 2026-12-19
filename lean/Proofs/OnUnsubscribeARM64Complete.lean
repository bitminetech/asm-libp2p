import Proofs.OnUnsubscribeARM64Search
import Proofs.OnUnsubscribeARM64Restore
import Proofs.OnUnsubscribeARM64AnnounceCall
import Proofs.OnUnsubscribeARM64Retain
import Proofs.OnUnsubscribeARM64Release
import Proofs.OnUnsubscribeARM64Loop

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem finishTopic (e : Boundary c s) (yes : active c.a.q i)
    (h : AnnounceDone c s t i) :
    ∃ u, Segment c.base t (finalEvents c i (decide (release c.a i t.mem))) u ∧
      At c s u (c.base+392) ∧ tidy c.a i (published c s i) (project c.a u.mem) := by
  by_cases b : release c.a i t.mem
  · rw [finalEvents,decide_eq_true b,if_pos rfl]
    exact releaseTopic e h yes b
  · rw [finalEvents,decide_eq_false b,if_neg (by decide)]
    exact retainTopic e h yes b

theorem depart (e : Boundary c s) (env : Environment c s)
    (yes : active c.a.q i) (h : Selected c s t i) :
    ∃ u tr, ActiveRun c i t u tr ∧ At c s u (c.base+392) ∧
      (result c s).2 (project c.a u.mem) ∧ TidyInput c s tr := by
  obtain ⟨a,first,start⟩ := prepare e h yes
  obtain ⟨b,xs,loop,last⟩ := traverse e env yes _ (Nat.zero_add _) start
  obtain ⟨d,setup,site⟩ := invokeAnnounce e last
  obtain ⟨v,ys,send,out⟩ := announceCall e env site yes
  obtain ⟨u,done,after,prior⟩ := finishTopic e yes out
  refine ⟨u,some (xs,ys,decide (release c.a i v.mem)),
    ⟨a,b,d,v,xs,ys,first,loop,setup,send,done,rfl⟩,after,?_,?_⟩
  · simp only [result,reference,yes.1,yes.2,if_true,Option.getD_some]
    exact prior
  · intro x y f eq
    cases eq
    exact ⟨i,_,yes,out.prior,rfl⟩

theorem closing (e : Boundary c s) (env : Environment c s)
    (h : LocatedRow c s t (OnUnsubscribe.target c.a.q)) :
    ∃ u tr, Ending c t u tr ∧ At c s u (c.base+392) ∧
      (result c s).2 (project c.a u.mem) ∧ TidyInput c s tr := by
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

theorem verified (entry : Entry c s) :
    ∃ tr u, Execution c s tr u ∧ Good c s u ∧ TidyInput c s tr := by
  obtain ⟨e,env⟩ := entry
  obtain ⟨a,lead,init⟩ := enter e
  obtain ⟨b,lookup,found⟩ := search e init
  obtain ⟨d,tr,last,ready,value,input⟩ := closing e env found
  obtain ⟨u,exitRun,abi,zero,foot,mem⟩ := finish e ready
  refine ⟨tr,u,⟨a,b,d,lead,lookup,last,exitRun⟩,⟨⟨zero,?_⟩,abi,foot⟩,input⟩
  change (result c s).2 (project c.a u.mem)
  rw [mem]
  exact value

end Libp2p.OnUnsubscribe.ARM64
