import Proofs.OnDialARM64Memory
namespace Libp2p.OnDial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)


theorem start (e : CallBoundary b s q) :
    ∃ u, Part b s q startPath s u ∧ Live s u (b+70608) ∧
      u.mem = prepared s q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.readReg64 .lr = b+48 ∧ out u = frame s+56 := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im3 := localImage e (savedPair s)
  have im4 := localImage e (insAll s)
  have im5 := localImage e (preparedAll s q)
  have w4 := ((savedPair s).2.2.1 (frame s+32) 8).trans (e.stack 32 (by decide)).2
  have w5 := ((insAll s).2.2.1 (frame s+40) 8).trans (e.stack 40 (by decide)).2
  have w6 := ((insAll s).2.2.1 (frame s+48) 8).trans (e.stack 48 (by decide)).2
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (e.stack 24 (by decide)).2
  have hflag : (q.transport <<< 10) + 1 = q.allocation.flags := e.valid.outbound.symm
  have readMode : (ins s).read64 (arg s+112) = q.transport := by
    refine Eq.trans ((insAll s).read64 ?_) e.fields.transport
    exact fun j hj h => (e.separate _ (.inl (.inl h))).2.1 (subrange 112 (by decide) ⟨⟨j,hj⟩,rfl⟩)
  have modeR := (insAll s).2.1 _ _ (e.eventR 112 (by decide))
  have hv : (ins s).read64 (clock s) = q.allocation.now := by
    refine Eq.trans ((insAll s).read64 ?_) e.fields.time
    exact fun j hj h => e.clockApart _ (.inl (.inl h)) ⟨⟨j,hj⟩,rfl⟩
  have hr := (insAll s).2.1 _ _ e.clockR
  simp [frame,word,ptr,arg,out,clock,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,
    prepared,flag,ins,saved,pair,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at a d im1 im3 im4 im5 g0 g1 g2 g3 w2 w3 w4 w5 w6 hr hv readMode modeR
  let v := roll b s startPath
  have test : Located b s startPath ∧ trace b s startPath = startPath.map (event b s q) ∧
      v.pc = (b+70608) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = prepared s q ∧ ptr v = ptr s ∧ arg v = frame s+40 ∧ v.readReg64 .lr = b+48 ∧ out v = frame s+56 := by
    simp [v,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,prepared,flag,ins,saved,pair,clock,im4,im5,w4,w5,w6,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,hr,hv,readMode,modeR,hflag,BitVec.add_comm 1#64 (q.transport <<< 10)]

    simp only [e.valid.outbound,flags] at im5 ⊢
    exact ⟨im5,by bv_omega,rfl⟩
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part AtIndex
    rw [← tr]
    exact loc.run
  · simp [v,ambient,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,prepared,flag,ins,saved,pair,clock,im4,im5,w4,w5,w6,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,hr,hv,readMode,modeR,hflag,BitVec.add_comm 1#64 (q.transport <<< 10)]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [v,ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),ne 6#5 (by decide),Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,prepared,flag,ins,saved,pair,clock,im4,im5,w4,w5,w6,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,hr,hv,readMode,modeR,hflag,BitVec.add_comm 1#64 (q.transport <<< 10)]

end Libp2p.OnDial.ARM64
