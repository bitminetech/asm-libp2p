import Proofs.QOpenedARM64Ranges
namespace Libp2p.QOpened.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


private theorem ownerExpr (q : Request) :
    BitVec.ofNat 64 q.lookup.geometry.start + BitVec.ofNat 64 q.owner * 1680#64 = ownerOffset q := by
  simp [ownerOffset,word,BitVec.ofNat_add,BitVec.ofNat_mul]


theorem stepTransport (e : CallBoundary b s q) (d : Live s t (b+88))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : localSlot q ≠ 0) (ho : Memory.read64 m (ptr s+localSlot q+8) = word q.owner)
    (ht : Memory.read64 m (ptr s+1296) = word q.lookup.geometry.start)
    (hf : Memory.read64 m (ptr s+ownerOffset q+8) = q.flags) (h0 : t.readReg64 .x0 = ptr s) (h4 : t.readReg64 .x4 = ptr s+localSlot q) :
    ∃ v, Part b s q transportPath t v ∧ Live s v (if q.flags &&& 1024 = 0 then (b+264) else (b+124)) ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x4 = ptr s+ownerOffset q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have hp := (localSlotRange e.valid nz).2
  have hc := (ownerRange e.valid nz).2
  have rg0 := (allChanges st).2.1 _ _ (e.stateRights ((localSlot q).toNat+8) (by omega)).1
  have rg1 := (allChanges st).2.1 _ _ (e.stateRights (1296) (by omega)).1
  have rg2 := (allChanges st).2.1 _ _ (e.stateRights ((ownerOffset q).toNat+8) (by omega)).1
  have swap := BitVec.add_comm (ownerOffset q) (ptr s)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0 rg2
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at rg0 rg1 rg2 swap ho ht hf fp align im h0 h4
  let v := roll b t transportPath
  have test : Located b t transportPath ∧ trace b t transportPath = transportPath.map (event b s q) ∧
      v.pc = (if q.flags &&& 1024 = 0 then (b+264) else (b+124)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x4 = ptr s+ownerOffset q := by
    by_cases eq : q.flags &&& 1024#64 = 0#64 <;> simp [v,transportPath,d.pc,d.running,d.sp,mem,rg0,rg1,rg2,swap,ho,ht,hf,fp,align,im,h0,h4,eq,ownerExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases eq : q.flags &&& 1024#64 = 0#64 <;> simp [ambient,v,transportPath,d.pc,d.running,d.sp,mem,rg0,rg1,rg2,swap,ho,ht,hf,fp,align,im,h0,h4,eq,ownerExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases eq : q.flags &&& 1024#64 = 0#64 <;> simp [ha,hb,hc,ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,transportPath,d.pc,d.running,d.sp,mem,rg0,rg1,rg2,swap,ho,ht,hf,fp,align,im,h0,h4,eq,ownerExpr,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
