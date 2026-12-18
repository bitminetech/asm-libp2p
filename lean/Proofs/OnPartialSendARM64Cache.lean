import Proofs.OnPartialSendARM64Flags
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

theorem cachePeer (e : CallBoundary b s q) (d : Live s t (b+100)) (mem : t.mem = staged s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (slot : t.readReg64 .x5 = slotOffset q) :
    ∃ u, Part b s q (cachePath) t u ∧ Live s u (if msg q = 0 then b+196 else b+116) ∧ u.mem = cached s q ∧ ptr u = ptr s ∧ arg u = arg s := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := localImage e (stagedAll s)
  have st1 := allChanges (restStack (indexedSafe s q) q)
  have st2 := allChanges (restStack (cacheSafe s q) q)
  have im1 := loaded e st1
  have im2 := loaded e st2
  have msgLen := messageValue e (scratchWrites (cacheSafe s q))
  have w0 := (e.stack 40 (by decide)).2
  have w1 := (e.stack 56 (by decide)).2
  have g0 := (stagedAll s).2.2.1 (frame s+40) 8
  have g1 := st1.2.2.1 (frame s+56) 8
  have rd := st2.2.1 _ _ e.decisionR

  simp [cached,indexed,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im im1 im2 msgLen w0 w1 p src ix slot g0 g1 rd
  let path := cachePath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if msg q = 0 then b+196 else b+116) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = cached s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s := by
    by_cases hz : msg q = 0#64 <;> simp [path,cachePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im1,im2,msgLen,w0,w1,p,src,ix,slot,g0,g1,rd,hz,cached,indexed]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (cachePath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : msg q = 0#64 <;> simp [ambient,path,cachePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im1,im2,msgLen,w0,w1,p,src,ix,slot,g0,g1,rd,hz,cached,indexed]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : msg q = 0#64 <;> simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,cachePath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,im1,im2,msgLen,w0,w1,p,src,ix,slot,g0,g1,rd,hz,cached,indexed]


end Libp2p.OnPartialSend.ARM64
