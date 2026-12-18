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


theorem start (e : Boundary r b s q) :
    ∃ v, Part r b s q savePath s v ∧ Live s v (if q.tag = 0 then (b+227) else (b+53)) ∧
      v.mem = saved s q ∧ arg v = ptr s ∧ ptr v = arg s ∧ v.regs.rcx = q.tag := by
  have im3 := localImage e (inputsAll s)
  have im4 := localImage e (savedAll s)
  have im5 := loaded e (allChanges (savedSafe s q))
  have im1 := localImage e (low s)
  have g1 := (e.stack 32 (by decide)).2
  have g2 := (e.stack 40 (by decide)).2
  have g3 := (e.stack 48 (by decide)).2
  have g4 := (e.stack 56 (by decide)).2
  have ca := e.branches 227 (by decide)
  have ar := e.inputR 16 (by decide)
  have br := e.inputR 32 (by decide)
  have av := (headerRead e (self _ _) 16 (by decide)).trans e.fields.wire
  have bv := (headerRead e (savedSafe s q) 32 (by decide)).trans e.fields.tag
  simp [frame,word,read,write,ptr,arg,out,link,BitVec.add_assoc,spilled,saved,inputs] at im1 g1 g2 g3 g4 ca im3 im4 im5 ar br av bv
  let v := roll s savePath
  have test : Located b s savePath ∧ trace s savePath = savePath.map (event b s q) ∧
      (∀ o ∈ savePath.map (event b s q), permits r o) ∧
      Live s v (if q.tag = 0 then (b+227) else (b+53)) ∧
      v.mem = saved s q ∧ arg v = ptr s ∧ ptr v = arg s ∧ v.regs.rcx = q.tag := by
    by_cases hz : q.tag = 0#64 <;> simp [hz,v,frame,savePath,spilled,saved,inputs,im1,g1,g2,g3,g4,ca,im3,im4,im5,ar,br,av,bv,live_iff,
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
