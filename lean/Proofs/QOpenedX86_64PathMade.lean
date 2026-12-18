import Proofs.HeapAllocX86_64Memory
import Proofs.QOpenedX86_64Ranges
namespace Libp2p.QOpened.X86_64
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

theorem stepMade (e : Boundary r b s q) (d : Live s t (b+314))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (retVal : read m (frame s+64) = allocated q)  :
    ∃ v, Part r b s q madePath t v ∧ Live s v (if allocated q = 0 then (b+326) else (b+324)) ∧
      v.mem = m ∧ v.regs.r8 = allocated q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have grant48 := (e.stack 64 (by decide)).1
  have canon := e.branches 326 (by decide)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at grant48 retVal canon im
  let v := roll t madePath
  have test : Located b t madePath ∧ trace t madePath = madePath.map (event b s q) ∧
      (∀ o ∈ madePath.map (event b s q), permits r o) ∧
      Live s v (if allocated q = 0 then (b+326) else (b+324)) ∧
      v.mem = m ∧ v.regs.r8 = allocated q := by
    by_cases hz : allocated q = 0#64 <;> simp [v,madePath,d.pc,d.running,d.sp,mem,grant48,retVal,canon,im,live_iff,regs,hz,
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

end Libp2p.QOpened.X86_64
