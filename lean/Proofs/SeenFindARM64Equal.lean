import Requirements.SeenFindARM64Equal
import Proofs.SeenFindARM64Safety
import Proofs.SeenFindARM64Unique

namespace Libp2p.SeenFind.ARM64
open Arm64
open IdxFind (Request DataAt cell record proposal SameLayout Word)
open IdxFind.ARM64 (Contains Access Observation)
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem verified {b : Word} {s : State} {q : Request} (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧
      t.mem.read64 (s.readReg64 .x2) = reference q ∧ t.mem = expected s q ∧
      Footprint s t ∧ (events b s q).length ≤ (10*q.count+22)*q.entries.length+40 := by
  obtain ⟨v,h⟩ := invoke e
  obtain ⟨last,regs,status,mem⟩ := finish e h
  refine ⟨_,⟨_,_,setup e,nested e,rfl,h.run,h.pc,last⟩,regs,status,?_,mem,?_,?_⟩
  · rw [mem]; exact readWordWrite _ _ _
  · rw [Footprint,mem]
    have f := finished s q
    exact ⟨f.1,fun a stack out => f.2.2.2 a (fun h => h.elim stack out)⟩
  · have := h.limit
    simp only [events,List.length_append,before,afterCall,List.length_cons,List.length_nil]
    omega

theorem publicTrace : PublicTraceClaim := by
  intro base s t q r es et layout job query output stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  obtain ⟨cells,records,len,needle,names⟩ := IdxFind.same_addresses layout (t.readReg64 .x0)
  simp only [events,frame,IdxFind.ARM64.events,IdxFind.ARM64.loopTrace,job,query,output,stack,
    proposal,cells,records,len,needle,names]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨_,run,_,_,_,_,frame,_⟩ := verified e
    exact ⟨_,run,frame,safe e⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨_,run,abi,_,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,IdxFind.ARM64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨t,run,abi,status,value,mods,_,bound⟩ := verified e
  · exact ⟨t,run,status,value,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,status,value,mods⟩

end Libp2p.SeenFind.ARM64
