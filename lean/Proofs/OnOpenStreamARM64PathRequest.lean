import Proofs.OnOpenStreamARM64Ranges
namespace Libp2p.OnOpenStream.ARM64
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


@[simp] private theorem pathFin68 : (68:Fin 90).val = 68 := rfl
@[simp] private theorem pathFin69 : (69:Fin 90).val = 69 := rfl
@[simp] private theorem pathFin70 : (70:Fin 90).val = 70 := rfl
@[simp] private theorem pathFin71 : (71:Fin 90).val = 71 := rfl
@[simp] private theorem pathFin72 : (72:Fin 90).val = 72 := rfl
@[simp] private theorem pathFin73 : (73:Fin 90).val = 73 := rfl
@[simp] private theorem pathFin74 : (74:Fin 90).val = 74 := rfl

theorem stepRequest (e : CallBoundary b s q) (d : Live s t (b+272))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
      :
    ∃ v, Part b s q requestPath t v ∧ Live s v (b-96512) ∧
      v.mem = ((Memory.write64 (Memory.write64 m (frame s+72) (32)) (frame s+80) (12))) ∧ v.readReg64 .x0 = out s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .lr = (b+300) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant72 := (grantStack e st 72 (by decide)).2
  have st1 := packet st (32) 32 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant80 := (grantStack e st1 80 (by decide)).2
  have st2 := packet st1 (12) 40 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant32 := (grantStack e st2 32 (by decide)).1
  have read32 := keep32 e st2
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant72 im1 grant80 im2 grant32 read32 fp align im
  let v := roll b t requestPath
  have test : Located b t requestPath ∧ trace b t requestPath = requestPath.map (event b s q) ∧
      v.pc = (b-96512) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 (Memory.write64 m (frame s+72) (32)) (frame s+80) (12))) ∧ v.readReg64 .x0 = out s ∧ v.readReg64 .x1 = frame s+72 ∧ v.readReg64 .lr = (b+300) := by
    simp [v,requestPath,d.pc,d.running,d.sp,mem,grant72,im1,grant80,im2,grant32,read32,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,requestPath,d.pc,d.running,d.sp,mem,grant72,im1,grant80,im2,grant32,read32,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 1#5 (by decide),ne 3#5 (by decide),v,requestPath,d.pc,d.running,d.sp,mem,grant72,im1,grant80,im2,grant32,read32,fp,align,im,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
