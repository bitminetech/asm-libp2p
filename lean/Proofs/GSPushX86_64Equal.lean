import Proofs.GSPushX86_64Attach
import Requirements.GSPushX86_64Equal

namespace Libp2p.GSPush.X86_64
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
  by_cases ok : accept q
  · rw [if_pos ok] at c c'
    subst y; subst y'
    exact segment_unique n n' rfl
  rw [if_neg ok] at c c'
  cases leaf_unique c.2.2.2.2.2 c'.2.2.2.2.2 rfl
  exact segment_unique n n' rfl

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 980 := by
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
  obtain ⟨e,pt,ar,sp,_⟩ := c
  have lim := HeapFree.X86_64.bound e

  rw [HeapFree.X86_64.events,pt,ar,sp] at lim
  unfold middle
  omega

theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ (¬accept q → ∀ u : Cpu, u.regs.rdi = s.regs.rdi → u.regs.rsi = s.regs.rsi → u.regs.rsp = frame s →
        HeapFree.X86_64.Safe u q.heap (middle b s q)) := by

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

  obtain ⟨y,heap,abi,zero,mem,mods,safe⟩ := HeapFree.X86_64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e (finishHeap ok h abi zero mem mods)
  have same : HeapFree.X86_64.events (b-53008) x q.heap = middle b s q := by
    rw [HeapFree.X86_64.events,h.state,h.request,h.stack]; rfl
  unfold HeapFree.X86_64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,?_,?_,exit⟩,kept,status,eq,foot,?_⟩
  · rw [before,if_neg ok]; exact front.append enter
  · rw [if_neg ok]; exact ⟨bd,h.state,h.request,h.stack,target h,heap⟩
  intro _ u pt ar sp
  simpa only [HeapFree.X86_64.Safe,HeapFree.X86_64.inside,HeapFree.X86_64.allowed,
    h.state,h.request,h.stack,pt,ar,sp] using safe

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,gates,appendTrace,tagPhase,flagsPhase,peerPhase,sizePhase,chunkPhase,
    attachPhase,releasePhase,middle,afterCall,frame,slot,same,input,stack]⟩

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
  · exact ⟨t,run,status,HeapFree.outcome e.valid.heap,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound run,HeapFree.writeBound e.valid.heap,fun _ other => unique other run⟩
  · exact ⟨t,run,status,mods⟩



end Libp2p.GSPush.X86_64
