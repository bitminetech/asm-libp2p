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


@[simp] private theorem pathFin68 : (68:Fin 80).val = 68 := rfl
@[simp] private theorem pathFin69 : (69:Fin 80).val = 69 := rfl
@[simp] private theorem pathFin70 : (70:Fin 80).val = 70 := rfl
@[simp] private theorem pathFin71 : (71:Fin 80).val = 71 := rfl
@[simp] private theorem pathFin72 : (72:Fin 80).val = 72 := rfl

theorem stepReject (e : CallBoundary b s q) (d : Live s t (b+272))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (val : Memory.read64 m (ptr s+1504) = word q.events)  :
    ∃ v, Part b s q rejectPath t v ∧ Live s v (b-2176) ∧
      v.mem = (m) ∧ v.readReg64 .x0 = ptr s+word q.events ∧ v.readReg64 .x1 = frame s+40 ∧ v.readReg64 .lr = (b+292) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant16 := (grantStack e st 16 (by decide)).1
  have read16 := keep16 e st
  have hi := e.valid.events.2.2
  have lo := e.valid.events.2.1
  have rg0 := (allChanges st).2.1 _ _ (e.stateRights (1504) (by omega)).1
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant16 read16 rg0 val fp align im
  let v := roll b t rejectPath
  have test : Located b t rejectPath ∧ trace b t rejectPath = rejectPath.map (event b s q) ∧
      v.pc = (b-2176) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (m) ∧ v.readReg64 .x0 = ptr s+word q.events ∧ v.readReg64 .x1 = frame s+40 ∧ v.readReg64 .lr = (b+292) := by
    simp [v,rejectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,val,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,rejectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,val,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 1#5 (by decide),ne 4#5 (by decide),v,rejectPath,d.pc,d.running,d.sp,mem,grant16,read16,rg0,val,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
