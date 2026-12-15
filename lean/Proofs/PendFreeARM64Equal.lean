import Requirements.PendFreeARM64Equal
import Proofs.PendFreeARM64Restore

namespace Libp2p.PendFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem unique (left : Run b s t q) (right : Run b s u q) : t = u := by
  obtain ⟨x,y,l,_,_,_,_,m,n⟩ := left
  obtain ⟨x',y',l',_,_,_,_,m',n'⟩ := right
  have := segment_unique l l' rfl
  subst x'
  have := HeapFree.ARM64.segment_unique m m' rfl
  subst y'
  exact segment_unique n n' rfl

theorem bound (run : Run b s t q) : (events b s q).length ≤ 934 := by
  obtain ⟨x,_,_,e,pt,ar,_⟩ := run
  have lim := HeapFree.ARM64.bound e
  change (HeapFree.ARM64.path _ (ptr x) (arg x) _).length ≤ 922 at lim
  rw [pt,ar] at lim
  simp only [events,List.length_append,show (before b s q).length = 10 from rfl,
    show (afterCall b s).length = 2 from rfl,middle]
  omega

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result s q ∧
      Footprint s t q ∧ ∀ u, ptr u = ptr s → arg u = frame s+16 →
      HeapFree.ARM64.Safe u q.heap (middle b s q) := by
  obtain ⟨x,enter,h⟩ := init e
  have bd := boundary e h
  obtain ⟨y,heap,abi,zero,mem,_,safe⟩ := HeapFree.ARM64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e (finishHeap h abi zero mem)
  have same : HeapFree.ARM64.events (b-84544) x q.heap = middle b s q := by
    change HeapFree.ARM64.path _ (ptr x) (arg x) _ = _
    rw [h.state,h.request]; rfl
  unfold HeapFree.ARM64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,enter,bd,h.state,h.request,h.link,heap,exit⟩,kept,status,eq,foot,?_⟩
  intro u pt ar o ho a ha
  change HeapFree.ARM64.Inside (ptr u) (arg u) _ _
  rw [pt,ar,←h.state,←h.request]
  exact safe o ho a ha

theorem publicTrace : PublicTraceClaim := by
  intro b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,middle,afterCall,frame,same,input,stack]⟩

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


end Libp2p.PendFree.ARM64
