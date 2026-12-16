import Proofs.StreamNewARM64Owner
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
def lowPath : List (Fin 68) := [27,28]

theorem lowFactor (e : CallBoundary b s q) (d : Live s t (b+108)) (mem : t.mem = checked s q)
    (x : t.readReg64 .x0 = ptr s) (y : t.readReg64 .x1 = arg s) (z : t.readReg64 .x3 = slot q)
    (r : t.readReg64 .x6 = ptr s+slot q) (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = conn q - word q.connections) :
    ∃ u, Part b s q (lowPath) t u ∧ Live s u (b+116) ∧ u.mem = checked s q ∧
      u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x3 = slot q ∧
      u.readReg64 .x6 = ptr s+slot q ∧ u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = conn q - word q.connections ∧ u.readReg64 .x5 = 0xb1fb1fb2 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges (slotRest e.valid s))
  have lo : ((0x1fb2#64 &&& ~~~(65535#64 <<< 16)) ||| (0xb1fb#64 <<< 16)) = 0xb1fb1fb2#64 := by decide
  have high : ((0xb1fb1fb2#64 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32)) = 0x1b1fb1fb2#64 := by decide
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x y z r c v im
  let path := lowPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+116 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = checked s q ∧
      (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x3 = slot q ∧
      (roll b t path).readReg64 .x6 = ptr s+slot q ∧ (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = conn q - word q.connections ∧ (roll b t path).readReg64 .x5 = 0xb1fb1fb2 := by
    simp [path,lowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,im,lo,high]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (lowPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,lowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,im,lo,high]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,lowPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,im,lo,high]


def factorPath : List (Fin 68) := [29]

theorem factor (e : CallBoundary b s q) (d : Live s t (b+116)) (mem : t.mem = checked s q)
    (x : t.readReg64 .x0 = ptr s) (y : t.readReg64 .x1 = arg s) (z : t.readReg64 .x3 = slot q)
    (r : t.readReg64 .x6 = ptr s+slot q) (c : t.readReg64 .x7 = ptr s+conn q)
    (val : t.readReg64 .x5 = 0xb1fb1fb2) (v : t.readReg64 .x4 = conn q - word q.connections) :
    ∃ u, Part b s q (factorPath) t u ∧ Live s u (b+120) ∧ u.mem = checked s q ∧
      u.readReg64 .x0 = ptr s ∧ u.readReg64 .x1 = arg s ∧ u.readReg64 .x3 = slot q ∧
      u.readReg64 .x6 = ptr s+slot q ∧ u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = conn q - word q.connections ∧ u.readReg64 .x5 = 7280992178 := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have im := loaded e (allChanges (slotRest e.valid s))
  have lo : ((0x1fb2#64 &&& ~~~(65535#64 <<< 16)) ||| (0xb1fb#64 <<< 16)) = 0xb1fb1fb2#64 := by decide
  have high : ((0xb1fb1fb2#64 &&& ~~~(65535#64 <<< 32)) ||| (0x1#64 <<< 32)) = 0x1b1fb1fb2#64 := by decide
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x y z r c v val im
  let path := factorPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+120 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = checked s q ∧
      (roll b t path).readReg64 .x0 = ptr s ∧ (roll b t path).readReg64 .x1 = arg s ∧ (roll b t path).readReg64 .x3 = slot q ∧
      (roll b t path).readReg64 .x6 = ptr s+slot q ∧ (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = conn q - word q.connections ∧ (roll b t path).readReg64 .x5 = 7280992178 := by
    simp [path,factorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,val,im,lo,high]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (factorPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,factorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,val,im,lo,high]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,factorPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,r,c,v,val,im,lo,high]


end Libp2p.StreamNew.ARM64
