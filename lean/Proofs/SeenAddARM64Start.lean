import Proofs.SeenAddReference
import Proofs.SeenAddARM64Memory
namespace Libp2p.SeenAdd.ARM64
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
    ∃ u, Part b s q startPath s u ∧ Live s u (if full q then b+36 else b+64) ∧
      u.mem = ins s ∧ ptr u = ptr s ∧ arg u = arg s := by
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have im1 := localImage e (paired s)
  have im3 := localImage e (savedPair s)
  have im4 := localImage e (insAll s)
  have i2 := localImage e ((paired s).word (v:=ptr s) (fun _ h => frameWord s 16 (by decide) h))
  have w4 := ((savedPair s).2.2.1 (frame s+32) 8).trans (e.stack 32 (by decide)).2
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (paired s).2.2.1 (frame s+16) 8
  have g3 := (paired s).2.2.1 (frame s+24) 8
  have w2 := (e.stack 16 (by decide)).2
  have w3 := (((paired s).word (v:=ptr s) (fun _ h => frameWord s 16 (by decide) h)).2.2.1
    (frame s+24) 8).trans (e.stack 24 (by decide)).2
  have used : (ins s).read64 (ptr s+1536) = word q.used := by
    refine Eq.trans ((insAll s).read64 ?_) e.fields.used
    exact fun j hj h => e.stackApart _ h (subrange 1536 (by have := e.valid.header; omega : 1536+8 ≤ q.extent) ⟨⟨j,hj⟩,rfl⟩)
  have rused := (insAll s).2.1 _ _ (e.stateRights 1536 (by have := e.valid.header; omega)).1
  have capacity : (ins s).read64 (ptr s+1376) = word q.capacity := by
    refine Eq.trans ((insAll s).read64 ?_) e.fields.capacity
    exact fun j hj h => e.stackApart _ h (subrange 1376 (by have := e.valid.header; omega : 1376+8 ≤ q.extent) ⟨⟨j,hj⟩,rfl⟩)
  have rcapacity := (insAll s).2.1 _ _ (e.stateRights 1376 (by have := e.valid.header; omega)).1
  simp [frame,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,
    ins,saved,pair,State.readReg64,RegFile.read,Reg.x29,Reg.lr] at a d im1 i2 im3 im4 g0 g1 g2 g3 w2 w3 w4 used capacity rused rcapacity
  have branch : q.used % 18446744073709551616 < q.capacity % 18446744073709551616 ↔ ¬ full q :=
    Nat.not_le.symm.trans (not_congr e.valid.fullTest)
  let v := roll b s startPath
  have test : Located b s startPath ∧ trace b s startPath = startPath.map (event b s q) ∧
      v.pc = (if full q then b+36 else b+64) ∧ v.status = .Running ∧ v.sp = frame s ∧ v.readReg64 .x29 = frame s ∧
      v.mem = ins s ∧ ptr v = ptr s ∧ arg v = arg s := by
    simp [v,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,ins,saved,pair,im4,i2,w4,used,capacity,rused,rcapacity,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,e.valid.fullTest]

    all_goals by_cases h : full q <;> simp [branch,h,w3] <;> bv_omega
  obtain ⟨loc,tr,pc,run,sp,fp,rest⟩ := test
  refine ⟨v,?_,⟨pc,run,sp,fp,?_,?_⟩,rest⟩
  · unfold Part
    rw [← tr]
    exact loc.run
  · simp [v,ambient,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,ins,saved,pair,im4,i2,w4,used,capacity,rused,rcapacity,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,e.valid.fullTest]
    all_goals split <;> simp [ambient]
  · intro i hi ha hb hc
    have ne (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
    simp [v,ha,hb,hc,ne 1#5 (by decide),ne 2#5 (by decide),ne 3#5 (by decide),ne 4#5 (by decide),ne 5#5 (by decide),Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.spAligned,word,startPath,frame,ins,saved,pair,im4,i2,w4,used,capacity,rused,rcapacity,VarintLength.ARM64.compare_carry,e.start,e.running,e.code,a,d,im1,im3,g0,g1,g2,g3,w2,w3,e.valid.fullTest]
    all_goals split <;> simp [ha,hb,hc,ne 4#5 (by decide),ne 5#5 (by decide)]

end Libp2p.SeenAdd.ARM64
