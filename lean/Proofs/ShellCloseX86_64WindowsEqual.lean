import Proofs.ShellCloseX86_64WindowsShutdown
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem project {post : Post}
    (pick : ∀ b s t r q rc n, verified b s t r q rc n → post b s t r q rc n) :
    Results post := by
  intro r b s refs e os owns
  obtain ⟨v,entry,atSlots,cur,ok⟩ := enter e
  have firstSpan : Span (context s) (size s).toNat (context s+40) 0 24 :=
    by rw [Span,if_pos rfl]; exact ⟨by decide,e.header,rfl⟩
  refine ⟨v,entry,?_⟩
  unfold fixedPlan fixedSlots
  refine walk e 24 _ _ _ _ firstSpan (by decide) (afterCounts e) ok atSlots cur ?_
  intro x m lo state step good track indexDone
  obtain ⟨y,transition,atEntries,cursor⟩ := switchStep e good state step (trackHeader e good track).1
  refine ⟨y,transition,?_⟩
  have bound := e.step.1
  have ne : stride s ≠ 0 := by intro eq; simp [eq] at bound
  have secondSpan : Span (context s) (size s).toNat (context s+entries s) (stride s) (capacity s) := by
    rw [Span,if_neg ne]
    exact ⟨bound,(entries s).toNat,e.startOffset.1,e.span,by simp [word]⟩
  have ge : lo ≤ index (context s) (context s+entries s) := by
    rw [indexDone rfl,index,BitVec.add_comm (context s),BitVec.add_sub_cancel]
    exact e.startOffset.1
  unfold dynamicPlan dynamicSlots
  refine walk e _ _ _ _ _ secondSpan e.count.2 ?_ good ?_ cursor ?_
  · intro j hj need
    apply track j hj
    unfold Needed at *
    omega
  · rw [if_neg (Nat.ne_of_gt e.count.1)]
    exact atEntries
  · intro z last offset zs inc valid tail _
    obtain ⟨u,done,final,ctx⟩ := doneStep e valid zs inc
    have flag := (trackHeader e valid tail).2
    refine ⟨u,done,?_⟩
    exact shutdown pick e os owns valid flag final ctx

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.1)
  have abi : ABIClaim := project (fun _ _ _ _ _ _ _ h => h.1)
  have safe : MemoryClaim := project (fun _ _ _ _ _ _ _ h => h.2.1)
  have cost : TerminationClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.2.1)
  have effects : EffectsClaim := project (fun _ _ _ _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.2.2.2,h.2.2.1⟩)
  have publicTrace : PublicTraceClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.2.2.1)
  exact ⟨ref,abi,safe,cost,⟨safe,effects⟩,publicTrace,⟨ref,safe⟩,
    ⟨by decide +kernel,publicTrace⟩,effects,ShellWsaEnd.X86_64.equal⟩

end Libp2p.ShellClose.X86_64.Windows
