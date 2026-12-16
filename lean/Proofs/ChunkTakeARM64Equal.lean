import Requirements.ChunkTakeARM64Equal
import Proofs.ChunkTakeARM64Partial
import Proofs.ChunkTakeARM64Release

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem unique (h : Run b s t q) (g : Run b s u q) : t = u := by
  obtain ⟨x,y,l,c,n⟩ := h
  obtain ⟨x',y',l',c',n'⟩ := g
  cases segment_unique l l' rfl
  by_cases ok : ¬complete q
  · rw [if_pos ok] at c c'
    subst y; subst y'
    exact segment_unique n n' rfl
  rw [if_neg ok] at c c'
  cases HeapFree.ARM64.segment_unique c.2.2.2.2 c'.2.2.2.2 rfl
  exact segment_unique n n' rfl

theorem bound (run : Run b s t q) : (events b s q).length ≤ 980 + 8*(count q).toNat := by
  have loopSize (x y : Word) (n : Nat) : (payloadTrace (copyStep b) x y n).length ≤ 8*n := by
    induction n generalizing x y with
    | zero => simp [payloadTrace]
    | succ n ih =>
      rw [payloadTrace,List.length_append]
      have := ih (x+1) (y+1)
      have : (copyStep b x y).length ≤ 8 := by simp [copyStep]
      omega
  have small : (before b s q).length ≤ 41 + 8*(count q).toNat := by
    have := loopSize (source (ptr s) q) (dest (dst s) q) (count q).toNat
    unfold before
    (repeat' split) <;> simp only [initial,clamp,prepareCopy,book,commitHead,partialHead,
      removeHead,clearTail,releasePhase,List.length_append,List.length_cons,List.length_nil] <;> omega
  have two : (afterCall b s).length = 2 := rfl
  simp only [events,List.length_append,two]
  by_cases ok : ¬complete q
  · rw [if_pos ok,List.length_nil]; omega
  obtain ⟨x,_,_,c,_⟩ := run
  rw [if_neg ok] at c ⊢
  obtain ⟨e,pt,ar,_⟩ := c
  have lim := HeapFree.ARM64.bound e

  change (HeapFree.ARM64.path _ (ptr x) (arg x) _).length ≤ 922 at lim
  rw [pt,ar] at lim
  unfold middle
  omega

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧
      Footprint s t q ∧ (complete q → ∀ u, ptr u = ptr s → arg u = arg s →
      HeapFree.ARM64.Safe u q.heap (middle b s q)) := by

  obtain ⟨w,front,held,entry⟩ := beginCopy e
  have st : Stable (working s q) s.mem w.mem := by
    rw [entry]
    exact widen (spilled s) (fun _ h => .inl h)
  have wordCount : word (count q).toNat = count q := by simp [word,HeapFree.word]
  rw [←wordCount] at held
  obtain ⟨u,_,_,body,ready,output⟩ := loop e held st (count q).isLt
    (fun j hj => ⟨e.sourceSpan j hj,e.sourceRead j hj⟩)
    (fun j hj => ⟨⟨⟨j,hj⟩,rfl⟩,e.dstWrite j hj⟩)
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

  obtain ⟨y,heap,abi,zero,mem,_,safe⟩ := HeapFree.ARM64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e (finishHeap full h abi zero mem)
  have same : HeapFree.ARM64.events (b-41552) x q.heap = middle b s q := by
    change HeapFree.ARM64.path _ (ptr x) (arg x) _ = _
    rw [h.state,h.request]; rfl
  unfold HeapFree.ARM64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,?_,?_,exit⟩,kept,status,eq,foot,?_⟩
  · rw [before,if_neg ok]; exact path.append enter
  · rw [if_neg ok]; exact ⟨bd,h.state,h.request,h.link,heap⟩
  intro _ u pt ar o ho a ha
  change HeapFree.ARM64.Inside (ptr u) (arg u) _ _
  rw [pt,ar,←h.state,←h.request]
  exact safe o ho a ha

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack buffer
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,initial,prepareCopy,commitHead,removeHead,clearTail,
    releasePhase,middle,afterCall,frame,same,input,stack,buffer]⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,safe⟩ := verified e
    exact ⟨_,run,safe⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,mods,_⟩ := verified e
  · exact ⟨t,run,status,mods,exactCount e.valid,HeapFree.outcome e.valid.heap⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,HeapFree.writeBound e.valid.heap,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.ChunkTake.ARM64
