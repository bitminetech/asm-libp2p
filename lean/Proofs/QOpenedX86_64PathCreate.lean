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

theorem stepCreate (e : Boundary r b s q) (d : Live s t (b+282))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.regs.rdi = ptr s) (h4 : t.regs.r8 = q.wire) :
    ∃ v, Part r b s q createPath t v ∧
      v.rip = (b-49520) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write m (frame s+96) (q.wire)) (frame s+104) (0))) (link s) (b+314)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+88 ∧ v.regs.rdx = frame s+64 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cCreate
  have linkW := e.linkW
  have grant80 := (e.stack 96 (by decide)).2
  have st1 := packet st (q.wire) 40 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant88 := (e.stack 104 (by decide)).2
  have st2 := packet st1 (0) 48 (by decide)
  have im2 := loaded e (allChanges st2)
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant80 im1 grant88 im2 callpc linkW im h0 h4
  let v := roll t createPath
  have test : Located b t createPath ∧ trace t createPath = createPath.map (event b s q) ∧
      (∀ o ∈ createPath.map (event b s q), permits r o) ∧
      v.rip = (b-49520) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write ((write (write m (frame s+96) (q.wire)) (frame s+104) (0))) (link s) (b+314)) ∧ v.regs.rdi = ptr s ∧ v.regs.rsi = frame s+88 ∧ v.regs.rdx = frame s+64 := by
    simp [v,createPath,d.pc,d.running,d.sp,mem,grant80,im1,grant88,im2,callpc,linkW,im,h0,h4,live_iff,regs,BitVec.sub_eq_add_neg,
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
