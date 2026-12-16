import Proofs.OnPartialScoreARM64Body
namespace Libp2p.OnPartialScore.ARM64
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

theorem comparePeer (e : CallBoundary b s q) (d : Live s t (b+68)) (mem : t.mem = saved s) (p : ptr t = ptr s) (src : arg t = arg s) (ix : t.readReg64 .x4 = peer q) (hh : t.readReg64 .x3 = expected q) (arow : t.readReg64 .x5 = q.header (row q)) :
    ∃ u, Part b s q (cmpPath) t u ∧ Live s u (if q.header (row q) = expected q then b+76 else b+148) ∧ u.mem = saved s ∧ ptr u = ptr s ∧ arg u = arg s ∧ u.readReg64 .x4 = peer q := by
  have stack := d.sp
  have fp := d.fp
  have im := localImage e (savedAll s)
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp im p src ix hh arow
  let path := cmpPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (if q.header (row q) = expected q then b+76 else b+148) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = saved s ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ (roll b t path).readReg64 .x4 = peer q := by
    by_cases hz : q.header (row q) = expected q <;> simp [path,cmpPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,


      im,p,src,ix,hh,arow,hz,OnStreamClose.ARM64.compare_z]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (cmpPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    by_cases hz : q.header (row q) = expected q <;> simp [ambient,path,cmpPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,


      im,p,src,ix,hh,arow,hz,OnStreamClose.ARM64.compare_z]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    by_cases hz : q.header (row q) = expected q <;> simp [ha,hb,hc,keepIndex i hi 0#5 (by decide),keepIndex i hi 1#5 (by decide),keepIndex i hi 2#5 (by decide),keepIndex i hi 3#5 (by decide),keepIndex i hi 4#5 (by decide),keepIndex i hi 5#5 (by decide),keepIndex i hi 6#5 (by decide),keepIndex i hi 7#5 (by decide),
      path,cmpPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,


      im,p,src,ix,hh,arow,hz,OnStreamClose.ARM64.compare_z]


end Libp2p.OnPartialScore.ARM64
