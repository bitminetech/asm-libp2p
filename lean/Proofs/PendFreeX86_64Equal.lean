import Proofs.PendFreeX86_64Restore
import Requirements.PendFreeX86_64Equal

namespace Libp2p.PendFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem verified (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Preserved s t ∧ t.regs.rax = 0#64 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ ∀ u : Cpu, u.regs.rdi = s.regs.rdi → u.regs.rsi = slot s → u.regs.rsp = frame s →
        HeapFree.X86_64.Safe u q.heap (middle b s q) := by
  obtain ⟨x,enter,h⟩ := init e
  have bd := boundary e h
  obtain ⟨y,heap,abi,zero,mem,mods,safe⟩ := HeapFree.X86_64.verified bd
  obtain ⟨z,exit,kept,status,eq,foot⟩ := finish e h abi zero mem mods
  have same : HeapFree.X86_64.events (b-88640) x q.heap = middle b s q := by
    rw [HeapFree.X86_64.events,h.state,h.request,h.stack]; rfl
  unfold HeapFree.X86_64.Run at heap
  rw [same] at heap safe
  refine ⟨z,⟨x,y,enter,bd,h.state,h.request,h.stack,target h,heap,exit⟩,kept,status,eq,foot,?_⟩
  intro u pt ar sp
  simpa only [HeapFree.X86_64.Safe,HeapFree.X86_64.inside,HeapFree.X86_64.allowed,
    h.state,h.request,h.stack,pt,ar,sp] using safe

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et same input stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  exact ⟨_,_,left,right,by simp only [events,before,middle,afterCall,frame,slot,same,input,stack]⟩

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



end Libp2p.PendFree.X86_64
