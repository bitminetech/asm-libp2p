import Proofs.ShellInitX86_64WindowsStartup
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem allPaths : Results verified := by
  intro r b s refs e os
  obtain ⟨u,first,sent⟩ := enter e
  obtain ⟨v,entry,run,back⟩ := invoke e sent
  refine ⟨u,v,first,entry,run,fun _ y => leafUnique y run rfl,firstPart e sent,?_⟩
  unfold Continue
  by_cases validInput : valid (params s)
  · by_cases short : (size s).toNat < required (params s)
    · have bad : action (params s) (size s) = .short := by simp [action,validInput,short]
      obtain ⟨x,mid,exit⟩ := small e back validInput short
      rw [bad]
      exact ⟨_,mid,failed e refs (by simp [smallTrace]) exit (by simp [bad]) (by simp [result,bad])⟩
    · have good : action (params s) (size s) = .initialize := by simp [action,validInput,short]
      have room : Room (context s) (size s) (params s) := ⟨validInput,Nat.le_of_not_lt short⟩
      obtain ⟨x,mid,h,st⟩ := fill e room back
      rw [good]
      exact ⟨_,mid,success e os room refs x h st⟩
  · have bad : action (params s) (size s) = .invalid := by simp [action,validInput]
    obtain ⟨x,mid,exit⟩ := reject e back validInput
    rw [bad]
    exact ⟨_,mid,failed e refs (by simp [rejectTrace]) exit (by simp [bad]) (by simp [result,bad])⟩

theorem project {post : Post}
    (pick : ∀ b s t refs more rc n, verified b s t refs more rc n → post b s t refs more rc n) :
    Results post := by
  intro r b s refs e os
  obtain ⟨u,v,seg,entry,run,unique,trace,paths⟩ := allPaths r b s refs e os
  refine ⟨u,v,seg,entry,run,unique,trace,?_⟩
  have finish {x more rc n} (h : Finish verified r b s x refs more rc n) :
      Finish post r b s x refs more rc n := by
    obtain ⟨t,steps,out⟩ := h
    exact ⟨_,steps,pick _ _ _ _ _ _ _ out⟩
  unfold Continue at *
  split at paths <;> obtain ⟨x,mid,h⟩ := paths
  · exact ⟨_,mid,finish h⟩
  · exact ⟨_,mid,finish h⟩
  · obtain ⟨ok,stk,ctx,y,steps,ready,only,next⟩ := h
    refine ⟨_,mid,ok,stk,ctx,y,steps,ready,only,?_⟩
    intro z rc more reply
    obtain ⟨w,tail,cost,endRun⟩ := next z rc more reply
    exact ⟨_,tail,cost,finish endRun⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.1)
  have abi : ABIClaim := project (fun _ _ _ _ _ _ _ h => h.1)
  have safe : MemoryClaim := project (fun _ _ _ _ _ _ _ h => h.2.1)
  have cost : TerminationClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.2.1)
  have effects : EffectsClaim := project (fun _ _ _ _ _ _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
  have publicTrace : PublicTraceClaim := project (fun _ _ _ _ _ _ _ h => h.2.2.2.2)
  have callees : Callees := ⟨ShellLayout.X86_64.equal,ShellWsaStart.X86_64.equal⟩
  exact ⟨ref,abi,safe,cost,⟨safe,effects⟩,publicTrace,⟨ref,safe⟩,
    ⟨by decide +kernel,publicTrace⟩,effects,callees⟩

end Libp2p.ShellInit.X86_64.Windows
