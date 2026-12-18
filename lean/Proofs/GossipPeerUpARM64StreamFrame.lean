import Proofs.StreamOpenARM64Equal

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



namespace CallerFrame

def Done (b : Word) (s t : State) (q : Request) :=
  Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧ Stable (owned s q) s.mem t.mem

theorem finish (e : CallBoundary b s q) (d : Live s t (b+424)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m) (x : Word) (value : t.readReg64 .x3 = x) :
    ∃ v, Part b s q finishPath t v ∧ Preserved s v ∧ ptr v = 0 ∧
      v.mem = Memory.write64 m (out s) x ∧ Stable (owned s q) s.mem v.mem := by
  obtain ⟨v,f,abi,status,res,_⟩ := StreamOpen.ARM64.finish e d mem st x value
  refine ⟨v,f,abi,status,res,?_⟩
  rw [res]
  exact allChanges (st.word (p:=out s) (v:=x) (fun _ h => .inr (.inr (.inl h))))

theorem abort (e : CallBoundary b s q) (d : Live s t (b+420))
    (st : Stable (Rest s q) (saved s) t.mem) (eq : Memory.write64 t.mem (out s) 0 = result b s q) :
    ∃ u, Chain b s q t u failure ∧ Done b s u q := by
  obtain ⟨v,p,h,mem,val⟩ := stepClear e d rfl st
  obtain ⟨u,f,abi,ok,r0,foot⟩ := finish e h mem st 0 val
  exact ⟨u,⟨v,p,u,f,rfl⟩,abi,ok,r0.trans eq,foot⟩

theorem noSlot (e : CallBoundary b s q) (zero : slot q = 0) (d : Live s t (b+404))
    (mem : t.mem = allocated b s q) (st : Stable (Rest s q) (saved s) (allocated b s q)) :
    ∃ u, Chain b s q t u (.code unusedPath :: .drop :: failure) ∧
      Done b s u q ∧ HeapFree.Outcome q.unused := by
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepUnused e d mem st
  have passed : v.mem = (dropMem b s q) := memory
  have args : dropArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  obtain ⟨w,run,h,st1,_,eq,freed⟩ := afterDrop e zero args held st
  have outEq : Memory.write64 w.mem (out s) 0 = result b s q := by
    rw [eq,result,reference]
    simp only [if_pos zero]
    rfl
  obtain ⟨x,f,done⟩ := abort e h st1 outEq
  exact ⟨x,⟨v,part,w,run,f⟩,done,freed⟩

theorem dispose (e : CallBoundary b s q) (rel : release q) (d : Live s t (b+212))
    (mem : t.mem = abandoned b s q) (st : Stable (Rest s q) (saved s) t.mem)
    (key : Memory.read64 t.mem (frame s+48) = slot q) :
    ∃ u, Chain b s q t u (cleanupRoute q) ∧ Done b s u q := by
  rw [mem] at st key
  obtain ⟨u,path,d1,m1,p1,addr⟩ := buildPacket e rel.1 d mem st key
  have h3 := (staged3Safe s st).1
  obtain ⟨v,part,held,memory,p0,p1,lr⟩ := stepRetire e d1 m1 h3 (nextPtr s q (abandoned b s q)) p1 addr
  have passed : v.mem = (disposeMem b s q) := memory
  have args : disposeArgs b s v q := ⟨held.pc,held.running,held.sp,lr,p0,p1,held.fp,passed⟩
  have head := packetHead e rel st args
  obtain ⟨w,run,l,safe,_,eq⟩ := afterDispose e rel args held (staged4Safe s st).1
  obtain ⟨x,backPath,d2,m2⟩ := stepReturned e l rfl safe
  have ss : Stable (Rest s q) (saved s) x.mem := m2.symm ▸ safe
  have fg : Memory.write64 x.mem (out s) 0 = result b s q := by rw [m2,eq]; exact released b s rel
  obtain ⟨y,last,done⟩ := abort e d2 ss fg
  refine ⟨y,?_,done⟩
  unfold linkPath at path
  rw [head] at path
  unfold cleanupRoute
  rw [List.append_assoc]
  exact join path ⟨v,part,w,run,x,backPath,last⟩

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

end CallerFrame
end Libp2p.StreamOpen.ARM64
