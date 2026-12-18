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


private theorem ownerExpr (q : Request) :
    BitVec.ofNat 64 q.lookup.geometry.start + BitVec.ofNat 64 q.owner * 1680#64 = ownerOffset q := by
  simp [ownerOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul]


private theorem assocOwner (q : Request) (w : Word) :
    BitVec.ofNat 64 q.lookup.geometry.start + (BitVec.ofNat 64 q.owner * 1680#64 + w) = ownerOffset q + w := by
  rw [← BitVec.add_assoc, ownerExpr]

theorem stepTransport (e : Boundary r b s q) (d : Live s t (b+108))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : localSlot q ≠ 0) (ho : read m (ptr s+localSlot q+8) = word q.owner)
    (ht : read m (ptr s+1296) = word q.lookup.geometry.start)
    (hf : read m (ptr s+ownerOffset q+8) = q.flags) (h0 : t.regs.rdi = ptr s) (h4 : t.regs.r8 = ptr s+localSlot q) :
    ∃ v, Part r b s q transportPath t v ∧ Live s v (if q.flags &&& 1024 = 0 then (b+326) else (b+156)) ∧
      v.mem = m ∧ v.regs.rdi = ptr s ∧ v.regs.r8 = ptr s+ownerOffset q := by
  have im := loaded e (allChanges st)
  have regs := d.regs
  unfold Kept at regs
  have hp := (localSlotRange e.valid nz).2
  have hc := (ownerRange e.valid nz).2
  have rg0 := (e.stateRights ((localSlot q).toNat+8) (by omega)).1
  have rg1 := (e.stateRights (1296) (by omega)).1
  have rg2 := (e.stateRights ((ownerOffset q).toNat+8) (by omega)).1
  have swap := BitVec.add_comm (ownerOffset q) (ptr s)
  have sw : ∀ z, ownerOffset q + (ptr s + z) = ptr s + (ownerOffset q + z) := fun _ => by bv_omega
  have canon := e.branches 326 (by decide)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0 rg2
  simp [word,read,write,ptr,arg,out,BitVec.add_assoc] at rg0 rg1 rg2 swap sw ho ht hf canon im h0 h4
  let v := roll t transportPath
  have test : Located b t transportPath ∧ trace t transportPath = transportPath.map (event b s q) ∧
      (∀ o ∈ transportPath.map (event b s q), permits r o) ∧
      Live s v (if q.flags &&& 1024 = 0 then (b+326) else (b+156)) ∧
      v.mem = m ∧ v.regs.rdi = ptr s ∧ v.regs.r8 = ptr s+ownerOffset q := by
    by_cases eq : q.flags &&& 1024#64 = 0#64 <;> simp [v,transportPath,d.pc,d.running,d.sp,mem,rg0,rg1,rg2,swap,sw,ho,ht,hf,canon,im,h0,h4,live_iff,regs,eq,assocOwner,ownerExpr,ShellSize.X86_64.imul_low,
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
