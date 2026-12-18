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

theorem stepWaiting (e : CallBoundary b s q) (d : Live s t (b+72))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (nz : localSlot q ≠ 0) (val : Memory.read64 m (ptr s+localSlot q+16) = q.existing) (h4 : t.readReg64 .x4 = localSlot q) :
    ∃ v, Part b s q waitingPath t v ∧ Live s v (if q.existing = 0 then (b+88) else (b+264)) ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x4 = ptr s+localSlot q := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant16 := (grantStack e st 16 (by decide)).1
  have read16 := keep16 e st
  have hp := (localSlotRange e.valid nz).2
  have rg0 := (allChanges st).2.1 _ _ (e.stateRights ((localSlot q).toNat+16) (by omega)).1
  have swap := BitVec.add_comm (localSlot q) (ptr s)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at rg0
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant16 read16 rg0 swap val fp align im h4
  let v := roll b t waitingPath
  have test : Located b t waitingPath ∧ trace b t waitingPath = waitingPath.map (event b s q) ∧
      v.pc = (if q.existing = 0 then (b+88) else (b+264)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = m ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x4 = ptr s+localSlot q := by
    by_cases eq : q.existing = 0#64 <;> simp [v,waitingPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,swap,val,fp,align,im,h4,eq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; by_cases eq : q.existing = 0#64 <;> simp [ambient,v,waitingPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,swap,val,fp,align,im,h4,eq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; by_cases eq : q.existing = 0#64 <;> simp [ha,hb,hc,ne 0#5 (by decide),ne 4#5 (by decide),ne 3#5 (by decide),v,waitingPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,swap,val,fp,align,im,h4,eq,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
