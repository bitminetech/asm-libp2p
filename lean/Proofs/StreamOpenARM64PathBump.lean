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



theorem stepBump (e : CallBoundary b s q) (d : Live s t (b+68))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
     (h0 : t.readReg64 .x0 = ptr s) (h3 : t.readReg64 .x3 = ptr s+conn q) (h5 : t.readReg64 .x5 = q.nextId) (h6 : t.readReg64 .x6 = (if yamux q then 2 else 1)) :
    ∃ v, Part b s q bumpPath t v ∧ Live s v (b+76) ∧
      v.mem = Memory.write64 m (ptr s+conn q+1488) (following q) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x5 = q.nextId := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have gr := ((allChanges st).2.2.1 _ _).trans (connAccess e 1488 (by decide)).2
  have swap : (if yamux q then (2:Word) else 1) + q.nextId = following q := BitVec.add_comm _ _
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at gr swap fp align im h0 h3 h5 h6
  let v := roll b t bumpPath
  have test : Located b t bumpPath ∧ trace b t bumpPath = bumpPath.map (event b s q) ∧
      v.pc = (b+76) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = Memory.write64 m (ptr s+conn q+1488) (following q) ∧ v.readReg64 .x0 = ptr s ∧ v.readReg64 .x5 = q.nextId := by
    simp [v,bumpPath,d.pc,d.running,d.sp,mem,gr,swap,fp,align,im,h0,h3,h5,h6,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,bumpPath,d.pc,d.running,d.sp,mem,gr,swap,fp,align,im,h0,h3,h5,h6,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 6#5 (by decide),v,bumpPath,d.pc,d.running,d.sp,mem,gr,swap,fp,align,im,h0,h3,h5,h6,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.StreamOpen.ARM64
