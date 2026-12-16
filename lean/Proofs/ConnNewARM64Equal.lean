import Proofs.ConnNewARM64Bound
namespace Libp2p.ConnNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

theorem publicTrace : PublicTraceClaim := by
  intro b s t q r es et layout sl qu heap p a o sp
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have f : frame s = frame t := by rw [frame,frame,sp]
  refine ⟨_,_,left,right,?_,?_,?_⟩
  · have ev : event b s q = event b t r := by
      funext i
      simp only [event,sl,p,a,o,f]
    have hn : needsHeap q ↔ needsHeap r := by simp only [needsHeap,sl,qu]
    have recEq : rx q = rx r := by rw [rx,rx,heap]
    have sel : selectPath q = selectPath r := by rw [selectPath,selectPath,sl]
    have recp : receivePath q = receivePath r := by rw [receivePath,receivePath,recEq]
    have off : offset q = offset r := by rw [offset,offset,qu,recEq,sl]
    rw [ev,stages,stages,sel,recp,off]
    by_cases h : needsHeap r
    · rw [if_pos h,if_pos (hn.mpr h)]
    · rw [if_neg h,if_neg (mt hn.mp h)]
  · change AllocSlot.ARM64.publicTrace _ (frame s+40) (ptr s) (out s) q.table =
      AllocSlot.ARM64.publicTrace _ (frame t+40) (ptr t) (out t) r.table
    simp only [AllocSlot.ARM64.publicTrace,AllocSlot.ARM64.loopTrace,AllocSlot.stride,
      layout.1,layout.2.1,layout.2.2,f,p,o]
  · unfold heapTrace
    rw [heap]
    exact heapTrace_eq (q:=r) (t:=heapState s) (w:=heapState t) p
      (congrArg (·+64) f) (congrArg (·+72) f)

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,foot⟩ := verified e
    exact ⟨_,run,foot,AllocSlot.ARM64.equal,HeapAlloc.ARM64.equal⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,m,_⟩ := verified e
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,
    AllocSlot.ARM64.equal.timing,HeapAlloc.ARM64.equal.timing,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,z,m,_⟩ := verified e
  · exact ⟨t,run,z,outcome e.valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,z,m⟩


end Libp2p.ConnNew.ARM64
