import Proofs.OnPartialSendARM64Memory
namespace Libp2p.OnPartialSend.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem start (e : CallBoundary b s q) :
    ∃ u, Part b s q startPath s u ∧ Live s u (if q.enabled = 0 then b+232 else b+24) ∧
      u.mem = staged s ∧ ptr u = ptr s ∧ arg u = arg s := by
  have en := (readFixed e 1216 (by have := e.valid.key.header; omega) (stagedAll s)).trans e.fields.enabled
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im3 := localImage e (savedAll s)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 24 (by decide)).2
  have w4 := (e.stack 32 (by decide)).2
  have g4 := (savedAll s).2.2.1 (frame s+32) 8
  have im4 := localImage e (stagedAll s)
  have er := (stagedAll s).2.1 _ _ e.enableR
  simp [frame,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,
    staged,saved,pair,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at a d im1 im3 im4 g0 g1 g2 g3 g4 w2 w3 w4 en er
  let v := roll b s startPath
  have test : Located b s startPath ∧ trace b s startPath = startPath.map (event b s q) ∧
      v.pc = (if q.enabled = 0 then b+232 else b+24) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = staged s ∧ ptr v = ptr s ∧ arg v = arg s := by
    by_cases hz : q.enabled = 0#64 <;> simp [v,hz,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,staged,saved,pair,e.start,e.running,e.code,a,d,im1,im3,im4,g0,g1,g2,g3,g4,w2,w3,w4,en,er]
    all_goals try (constructor <;> bv_omega)
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · by_cases hz : q.enabled = 0#64 <;> simp [v,hz,ambient,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,staged,saved,pair,e.start,e.running,e.code,a,d,im1,im3,im4,g0,g1,g2,g3,g4,w2,w3,w4,en,er]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    by_cases hz : q.enabled = 0#64 <;> simp [v,hz,ha,hb,hc,ne 3#5 (by decide),Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,staged,saved,pair,e.start,e.running,e.code,a,d,im1,im3,im4,g0,g1,g2,g3,g4,w2,w3,w4,en,er]

end Libp2p.OnPartialSend.ARM64
