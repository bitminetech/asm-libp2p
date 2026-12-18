import Proofs.StreamOpenARM64Ranges
namespace Libp2p.StreamOpen.ARM64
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



theorem stepAllocate (e : CallBoundary b s q) (d : Live s t (b+76))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
     (h0 : t.readReg64 .x0 = ptr s) (h5 : t.readReg64 .x5 = wire q) :
    ∃ v, Part b s q allocatePath t v ∧ Live s v (b-72256) ∧
      v.mem = (Memory.write64 (Memory.write64 m (frame s+56) (wire q)) (frame s+64) (1)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (frame s+72) ∧ v.readReg64 .lr = (b+100) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := ((allChanges st).2.2.1 _ _).trans ((e.stack 56 (by decide)).2)
  have st1 := st.word (p:=frame s+56) (v:=wire q) (fun _ h => .inl (by have key : frame s+56 = frame s+48+word 8 := (by unfold word; bv_omega); rw [key] at h; exact subrange 8 (by decide) h))
  have im1 := loaded e (allChanges st1)
  have g2 := ((allChanges st1).2.2.1 _ _).trans ((e.stack 64 (by decide)).2)
  have st2 := st1.word (p:=frame s+64) (v:=1) (fun _ h => .inl (by have key : frame s+64 = frame s+48+word 16 := (by unfold word; bv_omega); rw [key] at h; exact subrange 16 (by decide) h))
  have im2 := loaded e (allChanges st2)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at g1 im1 g2 im2 fp align im h0 h5
  let v := roll b t allocatePath
  have test : Located b t allocatePath ∧ trace b t allocatePath = allocatePath.map (event b s q) ∧
      v.pc = (b-72256) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 m (frame s+56) (wire q)) (frame s+64) (1)) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (frame s+72) ∧ v.readReg64 .lr = (b+100) := by
    simp [v,allocatePath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,allocatePath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 4#5 (by decide),v,allocatePath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,fp,align,im,h0,h5,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
