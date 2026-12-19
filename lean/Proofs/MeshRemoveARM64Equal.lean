import Requirements.MeshRemoveARM64Equal
import Proofs.MeshRemoveARM64Restore
namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


theorem bound (b : Word) (s : State) (q : Request) : (events b s q).length ≤ 38 := by
  have h := ScoreMeshLeave.ARM64.bound (b+12080) s q.departure
  simp [events,before,inner,after]
  omega

theorem unique {v : State} (left : Execution b s u q) (right : Execution b s v q) : u = v := by
  obtain ⟨x,y,a,d,f⟩ := left
  obtain ⟨z,w,c,g,j⟩ := right
  have := segment_unique a c rfl
  subst z
  have := ScoreMeshLeave.ARM64.segment_unique d g rfl
  subst w
  exact segment_unique f j rfl

theorem verified (e : CallBoundary b s q) :
    ∃ t, Execution b s t q ∧ ABI s t ∧ ptr t = 0 ∧
      t.mem = result s q ∧ FlagsResult s t q ∧ Footprint s t := by
  obtain ⟨t,start,h⟩ := beginHeader e
  have entry := childEntry e h
  obtain ⟨v,mid,abi,status,mem,flags,_⟩ := ScoreMeshLeave.ARM64.verified entry
  obtain ⟨u,last,rest,zero,out,fp⟩ := finish e h abi status mem flags
  have same : ScoreMeshLeave.ARM64.events (b+12080) t q.departure = inner b s q := by
    have cell : t.readReg64 .x0 = s.readReg64 .x0 := h.cell
    have topic : t.readReg64 .x1 = s.readReg64 .x1 := h.topic
    simp only [inner,ScoreMeshLeave.ARM64.events,cell,topic,h.now,h.scoring]
  unfold ScoreMeshLeave.ARM64.Execution at mid
  rw [same] at mid
  refine ⟨u,⟨t,v,start,mid,last⟩,rest,zero,out,fp,?_⟩
  have fr := full (phase3 s q)
  rw [Footprint,out]
  exact ⟨fr.1,fr.2.2.2⟩

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et sp a d x y
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,after,inner,frame,ptr,arg,count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,ScoreMeshLeave.ARM64.events,sp,a,d,x,y]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,fp,_⟩ := verified e
    exact ⟨_,run,abi,fp,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,ScoreMeshLeave.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,fp,_⟩ := verified e
  · exact ⟨t,run,status,mods,fp⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound b s q,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩

end Libp2p.MeshRemove.ARM64
