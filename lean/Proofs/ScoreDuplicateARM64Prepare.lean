import Proofs.ScoreDuplicateARM64Writes
import Proofs.ScoreDuplicateARM64Window
namespace Libp2p.ScoreDuplicate.ARM64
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

theorem prepareArgs (e : CallBoundary b s q) (d : Live s t (b+104)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ u, Part b s q (preparePath) t u ∧ Live s u (b+124) ∧ u.mem = prepared s q 0 ∧ ptr u = ptr s ∧ arg u = frame s+40 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have im1 := loaded e (allChanges (restStack (indexedSafe s q) q))
  have w1 := (e.stack 40 (by decide)).2
  have g1 := (savedAll s).2.2.1 (frame s+40) 8
  have im2 := loaded e (allChanges (restStack (locationSafe s q) q))
  have w2 := (e.stack 48 (by decide)).2
  have g2 := (allChanges (restStack (indexedSafe s q) q)).2.2.1 (frame s+48) 8
  have im3 := loaded e (allChanges (restStack (preparedSafe s q 0) q))
  have w3 := (e.stack 56 (by decide)).2
  have g3 := (allChanges (restStack (locationSafe s q) q)).2.2.1 (frame s+56) 8

  simp [prepared,located,indexed,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a r0 r5 r8 im im1 im2 im3 w1 w2 w3 g1 g2 g3
  let path := preparePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+124) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = prepared s q 0 ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = frame s+40 := by
    simp [path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (preparePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,preparePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]

theorem penaltyArgs (e : CallBoundary b s q) (d : Live s t (b+132)) (mem : t.mem = saved s) (r0 : ptr t = ptr s) (r5 : t.readReg64 .x5 = word q.peer) (r8 : t.readReg64 .x6 = word q.topic) :
    ∃ u, Part b s q (penaltyPath) t u ∧ Live s u (b+152) ∧ u.mem = prepared s q 1 ∧ ptr u = ptr s ∧ arg u = frame s+40 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (savedAll s)
  have im1 := loaded e (allChanges (restStack (indexedSafe s q) q))
  have w1 := (e.stack 40 (by decide)).2
  have g1 := (savedAll s).2.2.1 (frame s+40) 8
  have im2 := loaded e (allChanges (restStack (locationSafe s q) q))
  have w2 := (e.stack 48 (by decide)).2
  have g2 := (allChanges (restStack (indexedSafe s q) q)).2.2.1 (frame s+48) 8
  have im3 := loaded e (allChanges (restStack (preparedSafe s q 1) q))
  have w3 := (e.stack 56 (by decide)).2
  have g3 := (allChanges (restStack (locationSafe s q) q)).2.2.1 (frame s+56) 8

  simp [prepared,located,indexed,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a r0 r5 r8 im im1 im2 im3 w1 w2 w3 g1 g2 g3
  let path := penaltyPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+152) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = prepared s q 1 ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = frame s+40 := by
    simp [path,penaltyPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (penaltyPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,penaltyPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),
      path,penaltyPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,r0,r5,r8,im,im1,im2,im3,w1,w2,w3,g1,g2,g3,prepared,located,indexed]


end Libp2p.ScoreDuplicate.ARM64
