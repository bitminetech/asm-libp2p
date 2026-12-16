import Proofs.StreamQueueX86_64Finish
namespace Libp2p.StreamQueue.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem copyBound (b a d : Word) (n : Nat) :
    (copyTrace (copyStep b) a d n).length = 6*n := by
  induction n generalizing a d with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace,List.length_append,ih]
    have len : (copyStep b a d).length = 6 := rfl
    omega

theorem bound (e : Boundary r b s q) : (events b s q).length ≤ 2640 + 6*q.count := by
  have heap : (allocTrace b s q).length ≤ 2600 := GSAlloc.X86_64.bound e.valid.heap
  have attach : (attachTrace b s q).length = 2 := by unfold attachTrace; split <;> rfl
  have body : (bodyTrace b s q).length = 6*q.count := copyBound _ _ _ _
  unfold events middleTrace
  split
  · simp [emptyTrace,startTrace,okTrace,endTrace] <;> omega
  split <;>
    simp only [firstTrace,startTrace,saveTrace,checkTrace,inspectTrace,commitTrace,
      endTrace,okTrace,failTrace,List.length_append,List.length_cons,List.length_nil] <;> omega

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
    obtain ⟨_,_,r1,r2,r3⟩ := x
    obtain ⟨_,_,s1,s2,s3⟩ := y
    cases segment_unique r1 s1 rfl
    cases GSAlloc.X86_64.segment_unique r2 s2 rfl
    exact segment_unique r3 s3 rfl

theorem tracePublic : PublicTraceClaim := by
  intro r b s t q bytes es w len input et state key stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  have size : q.count = w.count := len
  have offset : q.offset = w.offset := rfl
  have linkEq : q.link = w.link := rfl
  have tail : q.tail = w.tail := rfl
  have stream : q.stream = w.stream := rfl
  have allocEq : allocTrace b s q = allocTrace b t w := by
    change allocTrace b s q = allocTrace b t q
    unfold allocTrace GSAlloc.X86_64.events
    apply congrArg (fun f => (GSAlloc.plan q.heap).flatMap f)
    funext act
    cases act <;> simp only [GSAlloc.X86_64.record,GSAlloc.X86_64.arg,GSAlloc.X86_64.out,
      GSAlloc.X86_64.ptr,slot,frame,state,key,stack]
  refine ⟨_,_,left,right,?_⟩
  change ptr s = ptr t at state
  change arg s = arg t at key
  simp only [events,startTrace,saveTrace,checkTrace,inspectTrace,headTrace,tailTrace,commitTrace,okTrace,
    failTrace,endTrace,emptyTrace,firstTrace,attachTrace,bodyTrace,middleTrace,allocEq,
    StreamQueue.slot,dst,frame,slot,input,state,key,stack,size,offset,tail,stream]
theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,tracePublic,?_,⟨by decide +kernel,GSAlloc.X86_64.equal.timing,tracePublic⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,correct e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound e,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.StreamQueue.X86_64
