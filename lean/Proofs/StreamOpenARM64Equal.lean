import Proofs.StreamOpenARM64PathPropose
import Proofs.StreamOpenARM64PathCheckProposal
import Proofs.StreamOpenARM64PathSuccess
import Proofs.StreamOpenARM64Greet
import Proofs.StreamOpenARM64Bound
import Proofs.StreamOpenARM64Trace
import Proofs.StreamOpenARM64Resume
namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)



theorem propose (e : CallBoundary b s q) (ok : ready q) (d : Live s t (b+188))
    (mem : t.mem = offerMem b s q) (st : Stable (Rest s q) (saved s) t.mem)
    (key : Memory.read64 t.mem (frame s+48) = slot q) :
    ∃ u, Chain b s q t u (proposalRoute q) ∧ Done b s u q ∧ StreamPropose.Correct q.offer := by
  rw [mem] at st key
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepPropose e d mem st
  have passed : v.mem = (offerMem b s q) := memory
  have args : offerArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  obtain ⟨w,run,l,safe,status,eq,right,delta⟩ := afterOffer e ok args held st
  obtain ⟨x,branch,d2,m2⟩ := stepCheckProposal e l rfl safe status
  have st2 : Stable (Rest s q) (saved s) x.mem := m2.symm ▸ safe
  have key2 : Memory.read64 x.mem (frame s+48) = slot q := by
    rw [m2,storedSlot e delta]
    exact key
  unfold proposalRoute
  by_cases bad : StreamPropose.status q.offer ≠ 0
  · rw [if_pos bad] at d2 ⊢
    have lose : x.mem = abandoned b s q := by
      rw [abandoned,if_neg (not_not_intro ok.2),m2,eq]
    obtain ⟨y,path,done⟩ := dispose e ⟨ok.1,.inr bad⟩ d2 lose st2 key2
    exact ⟨y,⟨v,part,w,run,x,branch,path⟩,done,right⟩
  · rw [if_neg bad] at d2 ⊢
    obtain ⟨y,g,d3,m3,id⟩ := stepSuccess e d2 rfl st2 key2
    obtain ⟨z,f,abi,code,outEq,foot⟩ := finish e d3 m3 st2 (slot q) id
    rw [m2,eq,accepted b s ok (Classical.byContradiction bad)] at outEq
    exact ⟨z,⟨v,part,w,run,x,branch,y,g,z,f,rfl⟩,⟨abi,code,outEq,foot⟩,right⟩

theorem selectedRun (e : CallBoundary b s q) (nz : slot q ≠ 0) (d : Live s t (b+108))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q))
    (id : t.readReg64 .x3 = slot q) :
    ∃ u, Chain b s q t u (selectedRoute q) ∧ Done b s u q ∧
      StreamMsOut.Correct (hello q) ∧ (ready q → StreamPropose.Correct q.offer) := by
  obtain ⟨x,start,d1,m1,h,key,right⟩ := greet e nz d mem st id
  unfold selectedRoute
  by_cases bad : StreamMsOut.status (hello q) ≠ 0
  · rw [if_pos bad] at d1 ⊢
    have lose : x.mem = abandoned b s q := by rw [abandoned,if_pos bad,m1]
    obtain ⟨y,path,done⟩ := dispose e ⟨nz,.inl bad⟩ d1 lose h key
    exact ⟨y,join start path,done,right,fun ok => False.elim (bad ok.2)⟩
  · rw [if_neg bad] at d1 ⊢
    obtain ⟨y,path,done,complete⟩ := propose e ⟨nz,Classical.byContradiction bad⟩ d1 m1 h key
    exact ⟨y,join start path,done,right,fun _ => complete⟩

theorem verified (e : CallBoundary b s q) : ∃ t, Run b s t q ∧ Done b s t q ∧ Correct q := by
  obtain ⟨x,path,d,mem,st,val,alloc⟩ := allocateSlot e
  unfold Run route
  by_cases empty : slot q = 0
  · rw [if_pos empty] at d ⊢
    obtain ⟨t,tail,done,free⟩ := noSlot e empty d mem st
    exact ⟨t,join path tail,done,correct alloc (fun h => False.elim (h empty))
      (fun h => False.elim (h.1 empty)) (fun _ => free)⟩
  · rw [if_neg empty] at d ⊢
    obtain ⟨t,tail,done,first,second⟩ := selectedRun e empty d mem st val
    exact ⟨t,join path tail,done,correct alloc (fun _ => first) second (fun h => False.elim (empty h))⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q bytes e len f p src dst stack
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  unfold Run at right
  rw [sameRoute len] at right
  exact matched p src dst stack len left right

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,_,_,safe⟩,_⟩ := verified e
    exact ⟨t,run,safe,StreamNew.ARM64.equal,StreamMsOut.ARM64.equal,StreamPropose.ARM64.equal,StreamFree.ARM64.equal,HeapFree.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨t,run,⟨abi,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,abi,code,mods,ok⟩
  have ref : ReferenceClaim := by
    intro b s q e
    obtain ⟨t,run,⟨_,code,mods,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨timing,StreamNew.ARM64.equal.timing,StreamMsOut.ARM64.equal.timing,StreamPropose.ARM64.equal.timing,StreamFree.ARM64.equal.timing,HeapFree.ARM64.equal.timing,publicTrace⟩,effects⟩
  · intro b s q e
    obtain ⟨t,run,⟨abi,_⟩,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro b s q e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => chainUnique other run,boundChain run⟩

end Libp2p.StreamOpen.ARM64
