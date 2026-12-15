import Proofs.McDropTailX86_64Finish
namespace Libp2p.McDropTail.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



private theorem free_unique {r : PeerRelease.X86_64.Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : HeapFree.X86_64.Segment r b s xs t) (g : HeapFree.X86_64.Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


theorem bound (e : Boundary r b s q) : (events b s q).length ≤ 960 + 1000 * q.del.slots := by
  by_cases h : q.used = 0
  · simp [events,emptyTrace,lastTrace,h] <;> omega
  have bd : (delTrace b s q).length ≤ 1000*q.del.slots :=
    IdxDel.X86_64.traceBound _ _ _ _ _ (e.del h).valid
  obtain ⟨x,_,hx⟩ := first e h
  have bh := HeapFree.X86_64.bound (freeEntry e h hx)
  unfold HeapFree.X86_64.events at bh
  obtain ⟨_,_,base,key,sp,_⟩ := hx
  unfold ptr at base
  unfold arg at key
  rw [base,key,sp] at bh
  change (freeTrace b s q).length ≤ 930 at bh
  simp only [events,firstTrace,middleTrace,lastTrace,if_neg h,List.length_append,List.length_cons,List.length_nil]
  omega

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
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
    cases free_unique r2 s2 rfl
    cases segment_unique r3 s3 rfl
    exact IdxDel.X86_64.segment_unique r4 s4 rfl

theorem tracePublic : PublicTraceClaim := by
  intro r b s t q es et a d h
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,emptyTrace,firstTrace,middleTrace,
    lastTrace,freeTrace,delTrace,slot,frame,ptr,arg,a,d,h]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,IdxDel.X86_64.equal.timing.1,HeapFree.X86_64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · refine ⟨t,run,status,mods,?_⟩
    intro absent
    rw [mods,result,reference,if_pos absent]
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.McDropTail.X86_64
