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


theorem start (e : CallBoundary b s q) :
    ∃ v, Part b s q savePath s v ∧ Live s v (b-3840) ∧
      v.mem = lookupMem s q ∧ ptr v = ptr s ∧ arg v = arg s ∧ out v = (frame s+48) ∧ v.readReg64 .lr = b+64 := by
  have index := initIndex e
  have peers := initPeers e
  have he := peerEq q
  have im3 := localImage e (inputsAll s)
  have im4 := localImage e (savedAll s q)
  have im5 := loaded e (allChanges (resetOne e))
  have im6 := loaded e (allChanges (resetBoth e))
  have swap : peer q + ptr s = ptr s + peer q := BitVec.add_comm _ _
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im2 := localImage e ((paired s).word (p:=frame s+16) (v:=ptr s) (fun _ h => frameWord s 16 (by decide) h))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := ((paired s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := ((paired s).word (p:=frame s+16) (v:=ptr s) (fun _ h => frameWord s 16 (by decide) h)).2.2.1 (frame s+24) 8
  have w3 := (e.stack 24 (by decide)).2
  have g4 := ((inputsAll s).2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have g5 := (inputsAll s).2.1 _ _ (e.inputR 0 (by decide))
  have g6 := (inputsAll s).2.1 _ _ (e.stateRights 1328 (by have := peerRange e.valid; omega)).1
  have g7 := ((savedAll s q).2.2.1 _ _).trans (peerAccess e 168 (by decide)).2
  have g8 := ((allChanges (resetOne e)).2.2.1 _ _).trans (peerAccess e 176 (by decide)).2
  simp [frame,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr,lookupMem,reset,saved,inputs,pair] at a d im1 im2 g0 g1 g2 g3 w3 g4 g5 g6 g7 g8 im3 im4 im5 im6 swap index peers he
  let v := roll b s savePath
  have test : Located b s savePath ∧ trace b s savePath = savePath.map (event b s q) ∧
      v.pc = (b-3840) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = lookupMem s q ∧ ptr v = ptr s ∧ arg v = arg s ∧ out v = (frame s+48) ∧ v.readReg64 .lr = b+64 := by
    simp [v,frame,savePath,lookupMem,reset,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,g6,g7,g8,im3,im4,im5,im6,swap,index,peers,he,e.start,e.running,e.code,show s.sp + 18446744073709551504#64 = s.sp - 112#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · simp [ambient,v,frame,savePath,lookupMem,reset,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,g6,g7,g8,im3,im4,im5,im6,swap,index,peers,he,e.start,e.running,e.code,show s.sp + 18446744073709551504#64 = s.sp - 112#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [ha,hb,hc,ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),v,frame,savePath,lookupMem,reset,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,g6,g7,g8,im3,im4,im5,im6,swap,index,peers,he,e.start,e.running,e.code,show s.sp + 18446744073709551504#64 = s.sp - 112#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.GossipPeerUp.ARM64
