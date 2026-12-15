import Requirements.PeerEvictX86_64Equal
import Proofs.PeerEvictX86_64Safety
import Proofs.PeerEvictX86_64Unique

namespace Libp2p.PeerEvict.X86_64
open X86
open PeerRelease.X86_64 (Rights)

set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false

theorem verified {r : Rights} {b : Val} {s : Cpu} {q : Request} (e : Boundary r b s q) :
    ∃ t, Run r b s t q ∧ Frame s t ∧ t.regs.rax = 0#64 ∧
      t.mem.readSize .q s.regs.rcx = result q ∧ t.mem = expected b s q ∧
      Footprint s t q ∧ Safe b s q ∧ (events b s q).length ≤ 13*q.count+6*q.row.count+32 := by
  obtain ⟨u,v,pre,inner,resume⟩ := invoke e
  obtain ⟨t,post,regs,status,mem,value,foot⟩ := finish e resume
  exact ⟨t,⟨u,v,pre,inner,resume.pc,post⟩,regs,status,value,mem,foot,safe resume,bound resume⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q es et shape rows peers out stack
  obtain ⟨_,left,_⟩ := verified es
  obtain ⟨_,right,_⟩ := verified et
  refine ⟨_,_,left,right,?_⟩
  have sc (n : Nat) : scan b s q n = scan b t q n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [scan,ih,visit,peers]
  have l : leafTrace b s q = leafTrace b t q := by funext i; simp only [leafTrace,shape,rows,peers,frame,stack]
  simp only [events,before,initial,frame,sc,dispatch,middle,l,afterCall,shape,rows,peers,out,stack]

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨_,run,_,_,_,_,frame,safety,_⟩ := verified e
    exact ⟨_,run,frame,safety⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨_,run,abi,_,_,mods,_⟩ := verified e
    exact ⟨_,run,abi,mods⟩
  refine ⟨?_,⟨?_,PeerRelease.X86_64.equal⟩,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨t,run,abi,status,value,mods,_,_,bound⟩ := verified e
  · exact ⟨t,run,status,value,optimal q 0,mods⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,bound,fun _ other => unique other run⟩
  · exact ⟨t,run,status,value,mods⟩

end Libp2p.PeerEvict.X86_64
