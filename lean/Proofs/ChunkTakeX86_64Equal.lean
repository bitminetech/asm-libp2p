import Proofs.ChunkTakeX86_64Partial
import Proofs.ChunkTakeX86_64Release
import Requirements.ChunkTakeX86_64Equal

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,y,l,c,n⟩ := h
  obtain ⟨x',y',l',c',n'⟩ := g
  cases segment_unique l l' rfl
  by_cases ok : ¬complete q
  · rw [if_pos ok] at c c'
    subst y; subst y'
    exact segment_unique n n' rfl
  rw [if_neg ok] at c c'
  cases leaf_unique c.2.2.2.2.2 c'.2.2.2.2.2 rfl
  exact segment_unique n n' rfl

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 980 + 8*(count q).toNat := by
  have loopSize (x y : Word) (n : Nat) : (payloadTrace (copyStep b) x y n).length ≤ 8*n := by
    induction n generalizing x y with
    | zero => simp [payloadTrace]
    | succ n ih =>
      rw [payloadTrace,List.length_append]
      have := ih (x+1) (y+1)
      have : (copyStep b x y).length ≤ 8 := by simp [copyStep]
      omega
  have small : (before b s q).length ≤ 41 + 8*(count q).toNat := by
    have := loopSize (source s.regs.rdi q) (dest s.regs.rdx q) (count q).toNat
    unfold before
    (repeat' split) <;> simp only [initial,clamp,prepareCopy,book,commitHead,partialHead,
      removeHead,clearTail,releasePhase,List.length_append,List.length_cons,List.length_nil] <;> omega
  have two : (afterCall b s).length = 2 := rfl
  simp only [events,List.length_append,two]
  by_cases ok : ¬complete q
  · rw [if_pos ok,List.length_nil]; omega
  obtain ⟨x,_,_,c,_⟩ := run
  rw [if_neg ok] at c ⊢
  obtain ⟨e,pt,ar,sp,_⟩ := c
  have lim := HeapFree.X86_64.bound e

  rw [HeapFree.X86_64.events,pt,ar,sp] at lim
  unfold middle
  omega

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ (complete q → ∀ u : Cpu, u.regs.rdi = s.regs.rdi → u.regs.rsi = s.regs.rsi → u.regs.rsp = frame s →
        HeapFree.X86_64.Safe u q.heap (middle b s q)) := by

  obtain ⟨w,front,held,entry⟩ := beginCopy e
  have st : Stable (working s q) s.mem w.mem := by
    rw [entry]
    exact fun _ _ => rfl
  have wordCount : word (count q).toNat = count q := by simp [word,HeapFree.word]
  rw [←wordCount] at held
  obtain ⟨u,_,_,body,ready,output⟩ := loop e held st (count q).isLt
    (fun j hj => ⟨e.sourceSpan j hj,e.sourceRead j hj⟩)
    (fun j hj => ⟨⟨j,hj,rfl⟩,e.dstWrite j hj⟩)
  rw [entry] at output
  obtain ⟨v,stores,hv⟩ := commit e ready output
  have path := (front.append body).append stores
  rw [←List.append_assoc] at path
  by_cases ok : ¬complete q
  · obtain ⟨x,skip,hx⟩ := keepHead e ok hv
    obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e hx
    refine ⟨z,⟨x,x,?_,by rw [if_pos ok],exit⟩,kept,status,eq,foot,fun h => (ok h).elim⟩
    rw [before,if_pos ok]
    exact path.append skip
  have full := Classical.byContradiction ok
  obtain ⟨x,enter,h⟩ := release e full hv
  have bd := boundary e h

  obtain ⟨y,heap,abi,zero,mem,mods,safe⟩ := HeapFree.X86_64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e (finishHeap e full h abi zero mem mods)
  have same : HeapFree.X86_64.events (b-42752) x q.heap = middle b s q := by
    rw [HeapFree.X86_64.events,h.state,h.request,h.stack]; rfl
  unfold HeapFree.X86_64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,?_,?_,exit⟩,kept,status,eq,foot,?_⟩
  · rw [before,if_neg ok]; exact path.append enter
  · rw [if_neg ok]; exact ⟨bd,h.state,h.request,h.stack,target h,heap⟩
  intro _ u pt ar sp
  simpa only [HeapFree.X86_64.Safe,HeapFree.X86_64.inside,HeapFree.X86_64.allowed,
    h.state,h.request,h.stack,pt,ar,sp] using safe

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack buffer
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,initial,prepareCopy,commitHead,removeHead,clearTail,
    releasePhase,middle,afterCall,frame,slot,same,input,stack,buffer]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,exactCount e.valid,HeapFree.outcome e.valid.heap,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,HeapFree.writeBound e.valid.heap,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.ChunkTake.X86_64
