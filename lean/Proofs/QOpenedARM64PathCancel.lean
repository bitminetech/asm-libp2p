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

theorem stepCancel (e : CallBoundary b s q) (d : Live s t (b+152))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.readReg64 .x0 = ptr s) :
    ∃ v, Part b s q cancelPath t v ∧ Live s v (b-44048) ∧
      v.mem = ((Memory.write64 m (frame s+64) (4))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+48 ∧ v.readReg64 .x2 = out s ∧ v.readReg64 .lr = (b+172) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant64 := (grantStack e st 64 (by decide)).2
  have st1 := packet st (4) 24 (by decide)
  have im1 := loaded e (allChanges st1)
  have grant32 := (grantStack e st1 32 (by decide)).1
  have read32 := keep32 e st1
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant64 im1 grant32 read32 fp align im h0
  let v := roll b t cancelPath
  have test : Located b t cancelPath ∧ trace b t cancelPath = cancelPath.map (event b s q) ∧
      v.pc = (b-44048) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 m (frame s+64) (4))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+48 ∧ v.readReg64 .x2 = out s ∧ v.readReg64 .lr = (b+172) := by
    simp [v,cancelPath,d.pc,d.running,d.sp,mem,grant64,im1,grant32,read32,fp,align,im,h0,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,cancelPath,d.pc,d.running,d.sp,mem,grant64,im1,grant32,read32,fp,align,im,h0,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),v,cancelPath,d.pc,d.running,d.sp,mem,grant64,im1,grant32,read32,fp,align,im,h0,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
