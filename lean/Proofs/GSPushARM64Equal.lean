import Requirements.GSPushARM64Equal
import Proofs.GSPushARM64Attach

namespace Libp2p.GSPush.ARM64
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
  by_cases ok : accept q
  · rw [if_pos ok] at c c'
    subst y; subst y'
    exact segment_unique n n' rfl
  rw [if_neg ok] at c c'
  cases HeapFree.ARM64.segment_unique c.2.2.2.2 c'.2.2.2.2 rfl
  exact segment_unique n n' rfl

theorem bound (run : Run b s t q) : (events b s q).length ≤ 980 := by
  have small : (before b s q).length ≤ 41 := by
    unfold before gates appendTrace
    (repeat' split) <;> simp [tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,emptyPhase,fullPhase,
      attachPhase,releasePhase]
  have two : (afterCall b s).length = 2 := rfl
  simp only [events,List.length_append,two]
  by_cases ok : accept q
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
      Footprint s t q ∧ (¬accept q → ∀ u, ptr u = ptr s → arg u = arg s →
      HeapFree.ARM64.Safe u q.heap (middle b s q)) := by

  obtain ⟨w,front,hw,sel⟩ := checkGates e
  by_cases ok : accept q
  · rw [if_pos ok] at hw
    obtain ⟨u,chunk,hu,fill⟩ := prepare e ok hw (sel ok)
    obtain ⟨v,put,hv⟩ := attach e ok hu fill
    obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e hv
    refine ⟨z,⟨v,v,?_,by rw [if_pos ok],exit⟩,kept,status,eq,foot,fun h => (h ok).elim⟩
    rw [before,if_pos ok]
    exact front.append (chunk.append put)
  rw [if_neg ok] at hw
  obtain ⟨x,enter,h⟩ := release e hw
  have bd := boundary e h

  obtain ⟨y,heap,abi,zero,mem,_,safe⟩ := HeapFree.ARM64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e (finishHeap ok h abi zero mem)
  have same : HeapFree.ARM64.events (b-51552) x q.heap = middle b s q := by
    change HeapFree.ARM64.path _ (ptr x) (arg x) _ = _
    rw [h.state,h.request]; rfl
  unfold HeapFree.ARM64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,?_,?_,exit⟩,kept,status,eq,foot,?_⟩
  · rw [before,if_neg ok]; exact front.append enter
  · rw [if_neg ok]; exact ⟨bd,h.state,h.request,h.link,heap⟩
  intro _ u pt ar o ho a ha
  change HeapFree.ARM64.Inside (ptr u) (arg u) _ _
  rw [pt,ar,←h.state,←h.request]
  exact safe o ho a ha

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,gates,appendTrace,tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,
    attachPhase,releasePhase,middle,afterCall,frame,same,input,stack]⟩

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
  · exact ⟨t,run,status,mods,HeapFree.outcome e.valid.heap⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,HeapFree.writeBound e.valid.heap,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩


end Libp2p.GSPush.ARM64
