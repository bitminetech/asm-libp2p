import Proofs.OnDialARM64Copy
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



def stopPath : List (Fin 81) := [42]

theorem stopLoop (e : CallBoundary b s q) (d : Live s t (b+168)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (rowPtr : t.readReg64 .x8 = row (ptr s) q) (count : t.readReg64 .x9 = 0) :
    ∃ u, Part b s q (stopPath) t u ∧ Live s u (b+188) ∧ u.mem = m ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x8 = row (ptr s) q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)

  simp [row,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r2 r3 r4 r5 r6 rowPtr count
  let path := stopPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = (b+188) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = m ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x8 = row (ptr s) q := by
    simp [path,stopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,row]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part AtIndex
    rw [← show trace b t (stopPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,stopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,row]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,stopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,row]

theorem copyOne (e : CallBoundary b s q) (d : Live s t (b+168)) (mem : t.mem = m)
    (h : Stable (Rest s q) (ins s) m) (r0 : t.readReg64 .x0 = ptr s) (r1 : t.readReg64 .x1 = arg s) (r2 : t.readReg64 .x2 = out s) (r3 : t.readReg64 .x3 = offset q) (r4 : t.readReg64 .x4 = word q.count) (r5 : t.readReg64 .x5 = cursor (out s) q) (r6 : t.readReg64 .x6 = word (room q)) (rowPtr : t.readReg64 .x8 = row (ptr s) q) (nz : offset q ≠ 0)
    (j : Nat) (hi : j < q.idLen)  (src : t.readReg64 .x10 = arg s+64) (dst : t.readReg64 .x11 = row (ptr s) q+80) (count : t.readReg64 .x9 = word (j+1)) :
    ∃ u, AtIndex j b s q (loopPath) t u ∧ Live s u (b+168) ∧ u.mem = Memory.write8 m (row (ptr s) q+80+word j) (q.expected j) ∧ u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x2 = out s ∧ u.readReg64 .x3 = offset q ∧ u.readReg64 .x4 = word q.count ∧ u.readReg64 .x5 = cursor (out s) q ∧ u.readReg64 .x6 = word (room q) ∧ u.readReg64 .x8 = row (ptr s) q ∧ u.readReg64 .x10 = arg s+64 ∧ u.readReg64 .x11 = row (ptr s) q+80 ∧ u.readReg64 .x9 = word j := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges h)
  have bound := e.valid.bounded
  have dec : word (j+1) - 1#64 = word j := by
    rw [word,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  have ne : word (j+1) ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
    change j+1 = 0 at this
    omega
  have saved := writeID e nz h j hi
  have last := loaded e (allChanges saved)
  have locID : Contains (arg s) 128 (arg s+64+word j) := by
    refine ⟨⟨64+j,by omega⟩,?_⟩
    simp only [word,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have idVal := ((allChanges h).read8 _ (fun z => (e.separate _ z).2.1 locID)).trans (e.expected j hi)
  have rd := (allChanges h).2.1 _ _ (e.idR j hi)
  have wd := ((allChanges h).2.2.1 _ _).trans (e.idW j nz hi)

  simp [row,State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a im r0 r1 r2 r3 r4 r5 r6 rowPtr count idVal rd wd last src dst
  simp only [word] at dec ne
  let path := loopPath
  have loc : Located b t path ∧ trace b t path = path.map (eventAt b s q j) ∧
      (roll b t path).pc = (b+168) ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write8 m (row (ptr s) q+80+word j) (q.expected j) ∧ (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x2 = out s ∧ (roll b t path).readReg64 .x3 = offset q ∧ (roll b t path).readReg64 .x4 = word q.count ∧ (roll b t path).readReg64 .x5 = cursor (out s) q ∧ (roll b t path).readReg64 .x6 = word (room q) ∧ (roll b t path).readReg64 .x8 = row (ptr s) q ∧ (roll b t path).readReg64 .x10 = arg s+64 ∧ (roll b t path).readReg64 .x11 = row (ptr s) q+80 ∧ (roll b t path).readReg64 .x9 = word j := by
    simp [path,loopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,idVal,rd,wd,last,src,dst,row,dec,ne,BitVec.setWidth_setWidth_of_le,extendVal]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold AtIndex
    rw [← show trace b t (loopPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,loopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,idVal,rd,wd,last,src,dst,row,dec,ne,BitVec.setWidth_setWidth_of_le,extendVal]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide),keepReg i hi 11#5 (by decide),keepReg i hi 12#5 (by decide),keepReg i hi 13#5 (by decide),keepReg i hi 14#5 (by decide),keepReg i hi 15#5 (by decide),
      path,loopPath,Located,trace,event,eventAt,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,im,r0,r1,r2,r3,r4,r5,r6,rowPtr,count,idVal,rd,wd,last,src,dst,row,dec,ne,BitVec.setWidth_setWidth_of_le,extendVal]


end Libp2p.OnDial.ARM64
