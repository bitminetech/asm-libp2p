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

theorem stepCancel (e : Boundary r b s q) (d : Live s t (b+195))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.regs.rdi = ptr s) :
    ∃ v, Part r b s q cancelPath t v ∧
      v.rip = (b-46640) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write m (frame s+80) (4))) (link s) (b+222)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+64 ∧ v.regs.rdx = out s := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cCancel
  have linkW := e.linkW
  have grant64 := (e.stack 80 (by decide)).2
  have st1 := packet st (4) 24 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant32 := (e.stack 48 (by decide)).1
  have read32 := keep48 e st1
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant64 im1 grant32 read32 callpc linkW im h0
  let v := roll t cancelPath
  have test : Located b t cancelPath ∧ trace t cancelPath = cancelPath.map (event b s q) ∧
      (∀ o ∈ cancelPath.map (event b s q), permits r o) ∧
      v.rip = (b-46640) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write m (frame s+80) (4))) (link s) (b+222)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+64 ∧ v.regs.rdx = out s := by
    simp [v,cancelPath,d.pc,d.running,d.sp,mem,grant64,im1,grant32,read32,callpc,linkW,im,h0,live_iff,regs,BitVec.sub_eq_add_neg,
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
