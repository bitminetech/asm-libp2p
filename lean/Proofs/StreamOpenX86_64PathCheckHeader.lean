import Proofs.HeapAllocX86_64Memory
import Proofs.StreamOpenX86_64Ranges
namespace Libp2p.StreamOpen.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)



theorem stepCheckHeader (e : Boundary r b s q) (d : Live s t (b+238))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
     (h1 : t.regs.rax = StreamMsOut.status (hello q)) :
    ∃ v, Part r b s q checkHeaderPath t v ∧ Live s v (if StreamMsOut.status (hello q) ≠ 0 then (b+273) else (b+243)) ∧
      v.mem = m := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have ca : canonical (b+273#64) = true := e.branches 273 (by decide)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at ca im h1
  let v := roll t checkHeaderPath
  have test : Located b t checkHeaderPath ∧ trace t checkHeaderPath = checkHeaderPath.map (event b s q) ∧
      (∀ o ∈ checkHeaderPath.map (event b s q), permits r o) ∧
      Live s v (if StreamMsOut.status (hello q) ≠ 0 then (b+273) else (b+243)) ∧
      v.mem = m := by
    by_cases hz : StreamMsOut.status (hello q) = 0#64 <;> simp [v,checkHeaderPath,d.pc,d.running,d.sp,mem,ca,im,h1,live_iff,regs,hz,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨v,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.StreamOpen.X86_64
