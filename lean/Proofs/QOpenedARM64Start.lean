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


theorem start (e : CallBoundary b s q) :
    ∃ v, Part b s q savePath s v ∧ Live s v (if q.tag = 0 then (b+176) else (b+48)) ∧
      v.mem = saved s q ∧ arg v = ptr s ∧ ptr v = arg s ∧ v.readReg64 .x3 = q.tag := by
  have im3 := localImage e (inputsAll s)
  have im4 := localImage e (savedAll s)
  have im5 := loaded e (allChanges (savedSafe s q))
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
  have g5 := ((savedAll s).2.2.1 _ _).trans (e.stack 40 (by decide)).2
  have ar := (savedAll s).2.1 _ _ (e.inputR 16 (by decide))
  have br := (allChanges (savedSafe s q)).2.1 _ _ (e.inputR 32 (by decide))
  have av := (headerRead e (Stable.refl _ _) 16 (by decide)).trans e.fields.wire
  have bv := (headerRead e (savedSafe s q) 32 (by decide)).trans e.fields.tag
  simp [frame,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,State.readReg64,RegFile.read,Reg.x29,Reg.lr,spilled,saved,inputs,pair] at a d im1 im2 g0 g1 g2 g3 w3 g4 g5 im3 im4 im5 ar br av bv
  let v := roll b s savePath
  have test : Located b s savePath ∧ trace b s savePath = savePath.map (event b s q) ∧
      v.pc = (if q.tag = 0 then (b+176) else (b+48)) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = saved s q ∧ arg v = ptr s ∧ ptr v = arg s ∧ v.readReg64 .x3 = q.tag := by
    by_cases hz : q.tag = 0#64 <;> simp [hz,v,frame,savePath,spilled,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,im3,im4,im5,ar,br,av,bv,e.start,e.running,e.code,show s.sp + 18446744073709551488#64 = s.sp - 128#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · by_cases hz : q.tag = 0#64 <;> simp [ambient,hz,v,frame,savePath,spilled,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,im3,im4,im5,ar,br,av,bv,e.start,e.running,e.code,show s.sp + 18446744073709551488#64 = s.sp - 128#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    by_cases hz : q.tag = 0#64 <;> simp [ha,hb,hc,ne 0#5 (by decide),ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),hz,v,frame,savePath,spilled,saved,inputs,pair,a,d,im1,im2,g0,g1,g2,g3,w3,g4,g5,im3,im4,im5,ar,br,av,bv,e.start,e.running,e.code,show s.sp + 18446744073709551488#64 = s.sp - 128#64 by bv_omega,
      Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,logic]

end Libp2p.QOpened.ARM64
