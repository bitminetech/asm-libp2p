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


@[simp] private theorem pathFin57 : (57:Fin 80).val = 57 := rfl
@[simp] private theorem pathFin58 : (58:Fin 80).val = 58 := rfl
@[simp] private theorem pathFin59 : (59:Fin 80).val = 59 := rfl
@[simp] private theorem pathFin60 : (60:Fin 80).val = 60 := rfl
@[simp] private theorem pathFin61 : (61:Fin 80).val = 61 := rfl
@[simp] private theorem pathFin62 : (62:Fin 80).val = 62 := rfl

theorem stepCreate (e : CallBoundary b s q) (d : Live s t (b+228))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.readReg64 .x0 = ptr s) (h4 : t.readReg64 .x4 = q.wire) :
    ∃ v, Part b s q createPath t v ∧ Live s v (b-47008) ∧
      v.mem = ((Memory.write64 (Memory.write64 m (frame s+80) (q.wire)) (frame s+88) (0))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .x2 = frame s+48 ∧ v.readReg64 .lr = (b+252) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant80 := (grantStack e st 80 (by decide)).2
  have st1 := packet st (q.wire) 40 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant88 := (grantStack e st1 88 (by decide)).2
  have st2 := packet st1 (0) 48 (by decide)
  have im2 := loaded e (allChanges st2)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant80 im1 grant88 im2 fp align im h0 h4
  let v := roll b t createPath
  have test : Located b t createPath ∧ trace b t createPath = createPath.map (event b s q) ∧
      v.pc = (b-47008) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 (Memory.write64 m (frame s+80) (q.wire)) (frame s+88) (0))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .x2 = frame s+48 ∧ v.readReg64 .lr = (b+252) := by
    simp [v,createPath,d.pc,d.running,d.sp,mem,grant80,im1,grant88,im2,fp,align,im,h0,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,createPath,d.pc,d.running,d.sp,mem,grant80,im1,grant88,im2,fp,align,im,h0,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),v,createPath,d.pc,d.running,d.sp,mem,grant80,im1,grant88,im2,fp,align,im,h0,h4,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
