import Proofs.OnPartialSendARM64Cache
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

def Held (s u : State) :=
  u.readReg64 .x29 = frame s ∧ ambient u = ambient {s with sp := frame s} ∧ Kept s u

theorem findArgs (e : CallBoundary b s q) (d : Live s t (b+116)) (mem : t.mem = cached s q) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part b s q (findPath) t u ∧ Live s u (b-22512) ∧ u.mem = searching s q ∧ ptr u = ptr s ∧ arg u = arg s ∧ out u = frame s+48 ∧ u.readReg64 .lr = b+124 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges (restStack (cacheSafe s q) q))
  simp [indexed,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a p src im
  let path := findPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-22512) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = searching s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = arg s ∧ out (roll b t path) = frame s+48 ∧ (roll b t path).readReg64 .lr = b+124 := by
    simp [path,findPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,searching]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (findPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,findPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,searching]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),
      path,findPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,searching]

theorem findCall (e : CallBoundary b s q) (d : Live s t (b+116)) (mem : t.mem = cached s q) (p : ptr t = ptr s) (src : arg t = arg s) :
    ∃ u, Part b s q findPath t u ∧ Held s u ∧
      AtCall s u (b-22512) (b+124) (ptr s) (arg s) (searching s q) ∧ out u = frame s+48 := by
  obtain ⟨u,part,h,memory,state,input,outEq,retEq⟩ := findArgs e d mem p src
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩,outEq⟩


end Libp2p.OnPartialSend.ARM64
