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

theorem stepMatchConn (e : Boundary r b s q) (d : Live s t (b+156))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : localSlot q ≠ 0) (val : read m (ptr s+ownerOffset q+1664) = q.transport) (h0 : t.regs.rdi = ptr s) (h4 : t.regs.r8 = ptr s+ownerOffset q) :
    ∃ v, Part r b s q matchConnPath t v ∧ Live s v (if q.transport = q.connection then (b+181) else (b+326)) ∧
      v.mem = m ∧ v.regs.rdi = ptr s := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have grant24 := (e.stack 40 (by decide)).1
  have read24 := keep40 e st
  have eventR := (e.inputR 24 (by decide))
  have eventVal := (headerRead e st 24 (by decide)).trans e.fields.connection
  have hc := (ownerRange e.valid nz).2
  have rg0 := (e.stateRights ((ownerOffset q).toNat+1664) (by omega)).1
  have canon := e.branches 326 (by decide)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at grant24 read24 eventR eventVal rg0 val canon im h0 h4
  let v := roll t matchConnPath
  have test : Located b t matchConnPath ∧ trace t matchConnPath = matchConnPath.map (event b s q) ∧
      (∀ o ∈ matchConnPath.map (event b s q), permits r o) ∧
      Live s v (if q.transport = q.connection then (b+181) else (b+326)) ∧
      v.mem = m ∧ v.regs.rdi = ptr s := by
    by_cases eq : q.transport = q.connection <;> simp [v,matchConnPath,d.pc,d.running,d.sp,mem,grant24,read24,eventR,eventVal,rg0,val,canon,im,h0,h4,live_iff,regs,eq,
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
