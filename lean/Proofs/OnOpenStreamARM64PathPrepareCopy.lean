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

theorem stepPrepareCopy (e : CallBoundary b s q) (d : Live s t (b+152))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
    (size : Memory.read64 m (frame s+80) = word (bytes q)) (h2 : t.readReg64 .x2 = allocation q) :
    ∃ v, Part b s q prepareCopyPath t v ∧ Live s v (b-98288) ∧
      v.mem = ((Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0)) (frame s+104) (0))) ∧ v.readReg64 .x0 = frame s+72 ∧ v.readReg64 .x1 = arg s+40 ∧ v.readReg64 .x2 = ptr s+allocation q ∧ v.readReg64 .lr = (b+204) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant16 := (grantStack e st 16 (by decide)).1
  have read16 := keep16 e st
  have grant24 := (grantStack e st 24 (by decide)).1
  have read24 := keep24 e st
  have grant80 := (grantStack e st 80 (by decide)).1
  have grant88 := (grantStack e st 88 (by decide)).2
  have st1 := packet st (word (bytes q)) 48 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant112 := (grantStack e st1 112 (by decide)).2
  have st2 := packet st1 (word (bytes q)) 72 (by decide)
  have im2 := loaded e (allChanges st2)
  have grant72 := (grantStack e st2 72 (by decide)).2
  have st3 := packet st2 (0) 32 (by decide)
  have im3 := loaded e (allChanges st3)
  have grant96 := (grantStack e st3 96 (by decide)).2
  have st4 := packet st3 (0) 56 (by decide)
  have im4 := loaded e (allChanges st4)
  have grant104 := (grantStack e st4 104 (by decide)).2
  have st5 := packet st4 (0) 64 (by decide)
  have im5 := loaded e (allChanges st5)
  have swap := BitVec.add_comm (allocation q) (ptr s)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant16 read16 grant24 read24 grant80 size grant88 im1 grant112 im2 grant72 im3 grant96 im4 grant104 im5 swap fp align im h2
  let v := roll b t prepareCopyPath
  have test : Located b t prepareCopyPath ∧ trace b t prepareCopyPath = prepareCopyPath.map (event b s q) ∧
      v.pc = (b-98288) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+88) (word (bytes q))) (frame s+112) (word (bytes q))) (frame s+72) (0)) (frame s+96) (0)) (frame s+104) (0))) ∧ v.readReg64 .x0 = frame s+72 ∧ v.readReg64 .x1 = arg s+40 ∧ v.readReg64 .x2 = ptr s+allocation q ∧ v.readReg64 .lr = (b+204) := by
    simp [v,prepareCopyPath,d.pc,d.running,d.sp,mem,grant16,read16,grant24,read24,grant80,size,grant88,im1,grant112,im2,grant72,im3,grant96,im4,grant104,im5,swap,fp,align,im,h2,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,prepareCopyPath,d.pc,d.running,d.sp,mem,grant16,read16,grant24,read24,grant80,size,grant88,im1,grant112,im2,grant72,im3,grant96,im4,grant104,im5,swap,fp,align,im,h2,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 5#5 (by decide),v,prepareCopyPath,d.pc,d.running,d.sp,mem,grant16,read16,grant24,read24,grant80,size,grant88,im1,grant112,im2,grant72,im3,grant96,im4,grant104,im5,swap,fp,align,im,h2,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.OnOpenStream.ARM64
