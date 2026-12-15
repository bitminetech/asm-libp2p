import Requirements.SeenFindX86_64Equal
import Proofs.SeenFindX86_64Safety
import Proofs.SeenFindX86_64Unique

namespace Libp2p.SeenFind.X86_64
open X86 hiding Region
open IdxFind (Request DataAt cell record proposal SameLayout)
open IdxFind.X86_64 (Rights Preserved)
open VarintPut.X86_64 (Region Observation Within)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem verified {r : Rights} {b : Val} {s : Cpu} {q : Request} (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Frame s t ∧ t.regs.rax = 0 ∧
      t.mem.readSize .q s.regs.rdx = reference q ∧ t.mem = expected b s q ∧
      Footprint s t ∧ (events b s q).length ≤ (10*q.count+22)*q.entries.length+40 := by
  obtain ⟨v,h⟩ := invoke e
  obtain ⟨last,regs,status,mem⟩ := finish e h
  refine ⟨_,⟨_,_,setup e,nested e,stagedLink b s,h.run,h.pc,last⟩,regs,status,?_,mem,?_,?_⟩
  · rw [mem]; exact readStored _ _ _
  · rw [Footprint,mem]
    exact fun a stack out => finished b s q a (fun h => h.elim stack out)
  · have := h.limit
    simp only [events,List.length_append,before,afterCall,List.length_cons,List.length_nil]
    omega

theorem publicTrace : PublicTraceClaim := by
  intro rights base s t q r es et layout job query output stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  obtain ⟨cells,records,len,needle,names⟩ := IdxFind.same_addresses layout t.regs.rdi
  simp only [events,frame,inner,IdxFind.X86_64.publicTrace,IdxFind.X86_64.loopTrace,job,query,
    output,stack,IdxFind.proposal,cells,records,len,needle,names]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,frame,_⟩ := verified e
    exact ⟨_,run,frame,safe e⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,IdxFind.X86_64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,value,mods,_,bound⟩ := verified e
  · exact ⟨t,run,status,value,outcome e.valid⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,status,value,mods⟩

end Libp2p.SeenFind.X86_64
