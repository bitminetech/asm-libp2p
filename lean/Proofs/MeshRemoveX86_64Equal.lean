import Requirements.MeshRemoveX86_64Equal
import Proofs.MeshRemoveX86_64Restore
import Proofs.ScoreMeshLeaveX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshRemove.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}

theorem bound (b : Word) (s : Cpu) (q : Request) : (events b s q).length ≤ 41 := by
  have h := ScoreMeshLeave.X86_64.bound (b+13056) {s with regs := {s.regs with rsp := frame s}} q.departure
  simp [events,before,inner,after]
  omega

theorem unique {v : Cpu} (left : Execution r b s u q) (right : Execution r b s v q) : u = v := by
  obtain ⟨x,y,a,d,f⟩ := left
  obtain ⟨z,w,c,g,j⟩ := right
  have := segment_unique a c rfl
  subst z
  have := ScoreMeshLeave.X86_64.segment_unique d g rfl
  subst w
  exact segment_unique f j rfl

theorem verified (e : Boundary r b s q) :
    ∃ t, Execution r b s t q ∧ ABI s t ∧ t.regs.rax = 0 ∧
      t.mem = result b s q ∧ FlagsResult s t q ∧ Footprint s t := by
  obtain ⟨t,start,h⟩ := beginHeader e
  have entry := childEntry e h
  obtain ⟨v,mid,abi,status,mem,flags,_⟩ := ScoreMeshLeave.X86_64.verified entry
  obtain ⟨u,last,rest,zero,out,fp⟩ := finish e h abi status mem flags

  have same : ScoreMeshLeave.X86_64.events (b+13056) t q.departure = inner b s q := by
    simp only [inner,ScoreMeshLeave.X86_64.events,h.cell,h.topic,h.now,h.scoring,h.stk]
  unfold ScoreMeshLeave.X86_64.Execution at mid
  rw [same] at mid
  refine ⟨u,⟨t,v,start,mid,last⟩,rest,zero,out,fp,?_⟩
  rw [Footprint,out]
  exact full (phase3 b s q)

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et a d x y sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,after,inner,frame,ptr,arg,count,ScoreMeshLeave.X86_64.events,a,d,x,y,sp]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,ScoreMeshLeave.X86_64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.MeshRemove.X86_64
