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

theorem stepFind (e : CallBoundary b s q) (d : Live s t (b+48))
    (mem : t.mem = m) (st : Stable (Rest s q) (spilled s) m)
     (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = q.tag) :
    ∃ v, Part b s q findPath t v ∧ Live s v (b-78000) ∧
      v.mem = ((Memory.write64 m (frame s+56) (q.tag))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+56 ∧ v.readReg64 .x2 = frame s+48 ∧ v.readReg64 .lr = (b+64) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant56 := (grantStack e st 56 (by decide)).2
  have st1 := packet st (q.tag) 16 (by decide)
  have im1 := loaded e (allChanges st1)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at grant56 im1 fp align im h0 h3
  let v := roll b t findPath
  have test : Located b t findPath ∧ trace b t findPath = findPath.map (event b s q) ∧
      v.pc = (b-78000) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ((Memory.write64 m (frame s+56) (q.tag))) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x1 = frame s+56 ∧ v.readReg64 .x2 = frame s+48 ∧ v.readReg64 .lr = (b+64) := by
    simp [v,findPath,d.pc,d.running,d.sp,mem,grant56,im1,fp,align,im,h0,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,findPath,d.pc,d.running,d.sp,mem,grant56,im1,fp,align,im,h0,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),v,findPath,d.pc,d.running,d.sp,mem,grant56,im1,fp,align,im,h0,h3,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
