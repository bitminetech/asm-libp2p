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



theorem stepInspect (e : Boundary r b s q) (d : Live s t (b+125))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (val : read m (frame s+88) = slot q)  :
    ∃ v, Part r b s q inspectPath t v ∧ Live s v (if slot q = 0 then (b+536) else (b+139)) ∧
      v.mem = m ∧ v.regs.rcx = slot q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have gr := (e.stack 88 (by decide)).1
  have ca : canonical (b+536#64) = true := e.branches 536 (by decide)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at val gr ca im
  let v := roll t inspectPath
  have test : Located b t inspectPath ∧ trace t inspectPath = inspectPath.map (event b s q) ∧
      (∀ o ∈ inspectPath.map (event b s q), permits r o) ∧
      Live s v (if slot q = 0 then (b+536) else (b+139)) ∧
      v.mem = m ∧ v.regs.rcx = slot q := by
    by_cases hz : slot q = 0#64 <;> simp [v,inspectPath,d.pc,d.running,d.sp,mem,val,gr,ca,im,live_iff,regs,hz,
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
