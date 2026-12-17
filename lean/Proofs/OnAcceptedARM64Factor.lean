import Proofs.OnAcceptedARM64Copy
namespace Libp2p.OnAccepted.ARM64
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



def factorPath : List (Fin 59) := [41,42,43]

def stepFactor0 : List (Fin 59) := [41]
theorem factor0 (e : CallBoundary b s q) (d : Live s t (b+164)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q - word (OnAccepted.start q)) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) (r9 : t.readReg64 .x9 = header q) :
    ∃ u, Part b s q (stepFactor0) t u ∧ Live s u (b+168) ∧ u.mem = configured b s q ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q ∧ u.readReg64 .x10 = 0x1fb2#64 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  simp [adopt,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r2 r3 r4 r5 r7 r9
  let path := stepFactor0
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+168) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = configured b s q ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = header q ∧ (roll b t path).readReg64 .x10 = 0x1fb2#64 := by
    simp [path,stepFactor0,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r7,r9,adopt]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (stepFactor0) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,stepFactor0,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r7,r9,adopt]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,stepFactor0,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r2,r3,r4,r5,r7,r9,adopt]



def stepFactor1 : List (Fin 59) := [42]
theorem factor1 (e : CallBoundary b s q) (d : Live s t (b+168)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (prior : t.readReg64 .x10 = 0x1fb2#64)
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q - word (OnAccepted.start q)) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) (r9 : t.readReg64 .x9 = header q) :
    ∃ u, Part b s q (stepFactor1) t u ∧ Live s u (b+172) ∧ u.mem = configured b s q ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q ∧ u.readReg64 .x10 = 0xb1fb1fb2#64 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  simp [adopt,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im prior r2 r3 r4 r5 r7 r9
  let path := stepFactor1
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+172) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = configured b s q ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = header q ∧ (roll b t path).readReg64 .x10 = 0xb1fb1fb2#64 := by
    simp [path,stepFactor1,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (stepFactor1) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,stepFactor1,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,stepFactor1,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]



def stepFactor2 : List (Fin 59) := [43]
theorem factor2 (e : CallBoundary b s q) (d : Live s t (b+172)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (prior : t.readReg64 .x10 = 0xb1fb1fb2#64)
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q - word (OnAccepted.start q)) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) (r9 : t.readReg64 .x9 = header q) :
    ∃ u, Part b s q (stepFactor2) t u ∧ Live s u (b+176) ∧ u.mem = configured b s q ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q ∧ u.readReg64 .x10 = 0x1b1fb1fb2#64 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  simp [adopt,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im prior r2 r3 r4 r5 r7 r9
  let path := stepFactor2
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+176) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = configured b s q ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x7 = q.token ∧ (roll b t path).readReg64 .x9 = header q ∧ (roll b t path).readReg64 .x10 = 0x1b1fb1fb2#64 := by
    simp [path,stepFactor2,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (stepFactor2) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,stepFactor2,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),
      path,stepFactor2,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,prior,r2,r3,r4,r5,r7,r9,adopt]



theorem runFactor (e : CallBoundary b s q) (d : Live s t (b+164)) (mem : t.mem = configured b s q)
    (h : Stable (Rest s q) (ins s) (configured b s q))
    (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q - word (OnAccepted.start q)) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r7 : t.readReg64 .x7 = q.token) (r9 : t.readReg64 .x9 = header q) :
    ∃ u, Part b s q (factorPath) t u ∧ Live s u (b+176) ∧ u.mem = configured b s q ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q - word (OnAccepted.start q) ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x7 = q.token ∧ u.readReg64 .x9 = header q ∧ u.readReg64 .x10 = 0x1b1fb1fb2#64 := by
  obtain ⟨x,j,d1,m1,a2,a3,a4,a5,a7,a9,c⟩ := factor0 e d mem h r2 r3 r4 r5 r7 r9
  obtain ⟨y,k,d2,m2,b2,b3,b4,b5,b7,b9,v⟩ := factor1 e d1 m1 h c a2 a3 a4 a5 a7 a9
  obtain ⟨u,l,post⟩ := factor2 e d2 m2 h v b2 b3 b4 b5 b7 b9
  refine ⟨u,?_,post⟩
  unfold Part
  rw [show factorPath = stepFactor0 ++ stepFactor1 ++ stepFactor2 from rfl,List.map_append,List.map_append]
  exact Segment.append (Segment.append j k) l

end Libp2p.OnAccepted.ARM64
