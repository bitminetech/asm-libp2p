import Proofs.GossipPeerUpARM64Ranges
namespace Libp2p.GossipPeerUp.ARM64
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



theorem stepSubmit (e : CallBoundary b s q) (d : Live s t (b+148))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s q) m)
    (cfg12 : Memory.read64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+56) (2)) (frame s+64) (0)) (frame s+72) (0)) (ptr s+1160) = q.stream.offer.v12)
    (cfg13 : Memory.read64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+56) (2)) (frame s+64) (0)) (frame s+72) (0)) (ptr s+1208) = q.stream.offer.v13) (h0 : t.readReg64 .x0 = ptr s) :
    ∃ v, Part b s q submitPath t v ∧ Live s v (b+49568) ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+56) (2)) (frame s+64) (0)) (frame s+72) (0)) (frame s+80) (count q)) ∧ v.readReg64 .x0 = (ptr s) ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (frame s+88) ∧ v.readReg64 .lr = (b+204) := by
  have im := loaded e (allChanges st)
  have fp := d.fp
  have align := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have g1 := ((allChanges st).2.2.1 _ _).trans ((e.stack 56 (by decide)).2)
  have st1 := st.word (p:=frame s+56) (v:=2) (fun _ h => .inl (by have key : frame s+56 = frame s+48+word 8 := (by unfold word; bv_omega); rw [key] at h; exact subrange 8 (by decide) h))
  have im1 := loaded e (allChanges st1)
  have g2 := ((allChanges st1).2.2.1 _ _).trans ((e.stack 64 (by decide)).2)
  have st2 := st1.word (p:=frame s+64) (v:=0) (fun _ h => .inl (by have key : frame s+64 = frame s+48+word 16 := (by unfold word; bv_omega); rw [key] at h; exact subrange 16 (by decide) h))
  have im2 := loaded e (allChanges st2)
  have g3 := ((allChanges st2).2.2.1 _ _).trans ((e.stack 72 (by decide)).2)
  have st3 := st2.word (p:=frame s+72) (v:=0) (fun _ h => .inl (by have key : frame s+72 = frame s+48+word 24 := (by unfold word; bv_omega); rw [key] at h; exact subrange 24 (by decide) h))
  have im3 := loaded e (allChanges st3)
  have g4 := (allChanges st3).2.1 _ _ ((e.stateRights 1160 (by have := peerRange e.valid; omega)).1)
  have g5 := (allChanges st3).2.1 _ _ ((e.stateRights 1208 (by have := peerRange e.valid; omega)).1)
  have g6 := ((allChanges st3).2.2.1 _ _).trans ((e.stack 80 (by decide)).2)
  have st4 := st3.word (p:=frame s+80) (v:=count q) (fun _ h => .inl (by have key : frame s+80 = frame s+48+word 32 := (by unfold word; bv_omega); rw [key] at h; exact subrange 32 (by decide) h))
  have im6 := loaded e (allChanges st4)
  simp [word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr,count] at g1 im1 g2 im2 g3 im3 g4 g5 cfg12 cfg13 g6 im6 fp align im h0
  let v := roll b t submitPath
  have test : Located b t submitPath ∧ trace b t submitPath = submitPath.map (event b s q) ∧
      v.pc = (b+49568) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 m (frame s+56) (2)) (frame s+64) (0)) (frame s+72) (0)) (frame s+80) (count q)) ∧ v.readReg64 .x0 = (ptr s) ∧ v.readReg64 .x1 = (frame s+48) ∧ v.readReg64 .x2 = (frame s+88) ∧ v.readReg64 .lr = (b+204) := by
    simp [v,submitPath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,g3,im3,g4,g5,cfg12,cfg13,g6,im6,fp,align,im,h0,count,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · rw [← d.env]; simp [ambient,v,submitPath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,g3,im3,g4,g5,cfg12,cfg13,g6,im6,fp,align,im,h0,count,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    rw [← d.regs i hi ha hb hc]; simp [ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),v,submitPath,d.pc,d.running,d.sp,mem,g1,im1,g2,im2,g3,im3,g4,g5,cfg12,cfg13,g6,im6,fp,align,im,h0,count,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.GossipPeerUp.ARM64
