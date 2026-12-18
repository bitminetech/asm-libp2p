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

theorem stepReject (e : Boundary r b s q) (d : Live s t (b+336))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (val : read m (ptr s+1504) = word q.events)  :
    ∃ v, Part r b s q rejectPath t v ∧
      v.rip = (b-1984) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (m) (link s) (b+361)) ∧ v.regs.rdi = ptr s+word q.events ∧ v.regs.rsi = frame s+56 := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have callpc := e.cReject
  have linkW := e.linkW
  have grant16 := (e.stack 32 (by decide)).1
  have read16 := keep32 e st
  have hi := e.valid.events.2.2
  have lo := e.valid.events.2.1
  have rg0 := (e.stateRights (1504) (by omega)).1
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc,link,BitVec.sub_eq_add_neg] at grant16 read16 rg0 val callpc linkW im
  let v := roll t rejectPath
  have test : Located b t rejectPath ∧ trace t rejectPath = rejectPath.map (event b s q) ∧
      (∀ o ∈ rejectPath.map (event b s q), permits r o) ∧
      v.rip = (b-1984) ∧ v.ms = none ∧ v.regs.rsp = link s ∧ Kept s v ∧ v.mem = (write (m) (link s) (b+361)) ∧ v.regs.rdi = ptr s+word q.events ∧ v.regs.rsi = frame s+56 := by
    simp [v,rejectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,val,callpc,linkW,im,live_iff,regs,BitVec.sub_eq_add_neg,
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
