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



theorem finish (e : Boundary r b s q) (d : Live s t (b+562)) (mem : t.mem = m)
    (st : Stable (Rest s q) (saved s) m) (x : Word) (value : t.regs.rcx = x) :
    ∃ v, Part r b s q finishPath t v ∧ Preserved s v ∧ v.regs.rax = 0 ∧
      v.mem = write m (out s) x ∧ Footprint s v q := by
  have im := loaded e (allChanges st)
  have g1 := (e.stack 48 (by decide)).1
  have v1 := keep48 e st
  have g2 := e.outputW
  have change := wrote st (p:=out s) (v:=x) (fun _ h => .inr (.inr (.inr (.inl h))))
  have canon := e.canonicalRet
  unfold ret at canon
  have lr := (allChanges change).read (p:=s.regs.rsp) (fun _ a w => (e.separate _ w).2.2 a)
  have regs := d.regs
  unfold Kept at regs
  have back : frame s + 232#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have back8 : frame s + 240#64 = s.regs.rsp + 8#64 := by unfold frame; bv_omega
  have im1 := loaded e (allChanges change)
  simp [word,read,write,ptr,arg,out,link,BitVec.add_assoc,d.sp] at g1 v1 g2 canon lr regs back back8 im im1 value
  let v := roll t finishPath
  have test : Located b t finishPath ∧ trace t finishPath = finishPath.map (event b s q) ∧
      (∀ o ∈ finishPath.map (event b s q), permits r o) ∧
      Preserved s v ∧ v.regs.rax = 0 ∧ v.mem = write m (out s) x := by
    simp [v,finishPath,d.pc,d.running,d.sp,mem,g1,v1,g2,canon,lr,regs,back,back8,im,im1,value,Preserved,e.returnR,
      event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad,
      Handle.X86_64.shift,Slot.X86_64.advanced,ShellSize.X86_64.multiplied,ptr,arg,out,link,word,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.neFlag]
  obtain ⟨loc,tr,ok,abi,status,eq⟩ := test
  refine ⟨v,?_,abi,status,eq,?_⟩
  · unfold Part
    rw [← tr]
    exact loc.run e.code (tr.symm ▸ ok)
  · unfold Footprint
    rw [eq]
    exact allChanges change

end Libp2p.StreamOpen.X86_64
