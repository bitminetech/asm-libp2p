import Proofs.McDropTailARM64Finish
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem bound (e : CallBoundary b s q) : (events b s q).length ≤ 960 + 1000 * q.del.slots := by
  by_cases h : q.used = 0
  · simp [events,startTrace,emptyTrace,lastTrace,h] <;> omega
  have bd : (delTrace b s q).length ≤ 1000*q.del.slots :=
    IdxDel.ARM64.traceBound _ _ _ _ _ (e.del h).valid
  obtain ⟨x,_,hx⟩ := first e h
  have bh := HeapFree.ARM64.bound (freeEntry e h hx)
  unfold HeapFree.ARM64.events at bh
  obtain ⟨_,_,base,key,_⟩ := hx
  change HeapFree.ARM64.ptr x = ptr s at base
  change HeapFree.ARM64.arg x = arg s at key
  rw [base,key] at bh
  change (freeTrace b s q).length ≤ 922 at bh
  simp only [events,startTrace,firstTrace,middleTrace,lastTrace,if_neg h,List.length_append,List.length_cons,List.length_nil]
  omega

theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨v,x,last⟩ := h
  obtain ⟨w,y,last'⟩ := g
  suffices v = w by
    subst w
    exact segment_unique last last' rfl
  split at x
  · rename_i emp
    rw [if_pos emp] at y
    exact segment_unique x y rfl
  · rename_i nz
    rw [if_neg nz] at y
    obtain ⟨_,_,_,r1,r2,r3,r4⟩ := x
    obtain ⟨_,_,_,s1,s2,s3,s4⟩ := y
    cases segment_unique r1 s1 rfl
    cases HeapFree.ARM64.segment_unique r2 s2 rfl
    cases segment_unique r3 s3 rfl
    exact IdxDel.ARM64.segment_unique r4 s4 rfl

theorem tracePublic : PublicTraceClaim := by
  intro b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,startTrace,emptyTrace,firstTrace,middleTrace,
    lastTrace,freeTrace,delTrace,frame,a,d,h]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,IdxDel.ARM64.equal.timing.1,HeapFree.ARM64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,reference,if_pos absent]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.McDropTail.ARM64
