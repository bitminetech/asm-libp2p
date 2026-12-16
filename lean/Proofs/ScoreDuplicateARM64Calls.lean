import Proofs.ScoreDuplicateARM64Start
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

def Held (s u : State) :=
  u.readReg64 .x29 = frame s ∧ ambient u = ambient {s with sp := frame s} ∧ Kept s u

theorem deliverArgs (e : CallBoundary b s q) (d : Live s t (b+124)) (mem : t.mem = prepared s q 0) (p : ptr t = ptr s) (src : arg t = frame s+40) :
    ∃ u, Part b s q (deliverPath) t u ∧ Live s u (b-224) ∧ u.mem = accepted s q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.readReg64 .lr = b+128 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges (restStack (preparedSafe s q 0) q))
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a p src im
  let path := deliverPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b-224) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = accepted s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = frame s+40 ∧ (roll b t path).readReg64 .lr = b+128 := by
    simp [path,deliverPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,accepted]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (deliverPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,deliverPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,accepted]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,deliverPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,accepted]

theorem deliverCall (e : CallBoundary b s q) (d : Live s t (b+124)) (mem : t.mem = prepared s q 0) (p : ptr t = ptr s) (src : arg t = frame s+40) :
    ∃ u, Part b s q deliverPath t u ∧ Held s u ∧
      AtCall s u (b-224) (b+128) (ptr s) (frame s+40) (accepted s q) := by
  obtain ⟨u,part,h,memory,state,input,retEq⟩ := deliverArgs e d mem p src
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩⟩

theorem invalidArgs (e : CallBoundary b s q) (d : Live s t (b+152)) (mem : t.mem = prepared s q 1) (p : ptr t = ptr s) (src : arg t = frame s+40) :
    ∃ u, Part b s q (invalidPath) t u ∧ Live s u (b+14336) ∧ u.mem = rejected s q ∧ ptr u = ptr s ∧ arg u = frame s+40 ∧ u.readReg64 .lr = b+156 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges (restStack (preparedSafe s q 1) q))
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a p src im
  let path := invalidPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+14336) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = rejected s q ∧ ptr (roll b t path) = ptr s ∧ arg (roll b t path) = frame s+40 ∧ (roll b t path).readReg64 .lr = b+156 := by
    simp [path,invalidPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,rejected]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (invalidPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,invalidPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,rejected]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,invalidPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,p,src,im,rejected]

theorem invalidCall (e : CallBoundary b s q) (d : Live s t (b+152)) (mem : t.mem = prepared s q 1) (p : ptr t = ptr s) (src : arg t = frame s+40) :
    ∃ u, Part b s q invalidPath t u ∧ Held s u ∧
      AtCall s u (b+14336) (b+156) (ptr s) (frame s+40) (rejected s q) := by
  obtain ⟨u,part,h,memory,state,input,retEq⟩ := invalidArgs e d mem p src
  exact ⟨u,part,⟨h.fp,h.env,h.regs⟩,⟨h.pc,h.running,h.sp,retEq,state,input,memory⟩⟩


end Libp2p.ScoreDuplicate.ARM64
