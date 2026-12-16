import Proofs.StreamNewARM64OwnerProduct
import Proofs.StreamNewARM64Ready
namespace Libp2p.StreamNew.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)
def putFieldsPath : List (Fin 68) := [32,33,34,35,36,37,38]

theorem putFields (e : CallBoundary b s q) (d : Live s t (b+128))
    (mem : t.mem = m) (nz : slot q ≠ 0) (f0 : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (y : t.readReg64 .x1 = arg s)
    (z : t.readReg64 .x3 = slot q)
    (row : t.readReg64 .x6 = ptr s+slot q)
    (c : t.readReg64 .x7 = ptr s+conn q)
    (v : t.readReg64 .x4 = word q.owner) :
    ∃ u, Part b s q (putFieldsPath) t u ∧ Live s u (b+156) ∧ u.mem = Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer) ∧
      Ready s q (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer)) ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = slot q ∧
      u.readReg64 .x6 = ptr s+slot q ∧
      u.readReg64 .x7 = ptr s+conn q := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h0 := f0
  have im0 := loaded e (allChanges h0.st)
  have g0 := (rowGrant e h0.st nz 8 (by decide)).2
  have h1 := h0.store e nz 8 (by decide) (word q.owner)
  have im1 := loaded e (allChanges h1.st)
  have g1 := (rowGrant e h1.st nz 16 (by decide)).2
  have r1 := (allChanges h1.st).2.1 _ _ e.timeR
  have a1 := (readArg e h1.st 8 (by decide)).trans e.fields.wire
  have h2 := h1.store e nz 16 (by decide) (q.wire)
  have im2 := loaded e (allChanges h2.st)
  have g2 := (rowGrant e h2.st nz 24 (by decide)).2
  have r2 := (allChanges h2.st).2.1 _ _ e.localR
  have a2 := (readArg e h2.st 16 (by decide)).trans e.fields.flags
  have h3 := h2.store e nz 24 (by decide) (q.flags)
  have im3 := loaded e (allChanges h3.st)
  have g3 := (rowGrant e h3.st nz 56 (by decide)).2
  have r3 := (ownerGrant e h3.st 16 (by decide)).1
  have a3 := (h3.ownerRead e 16 (by decide)).trans e.fields.peer
  have h4 := h3.store e nz 56 (by decide) (q.peer)
  have final := h4
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x y z row c v im0 g0 im1 g1 r1 a1 im2 g2 r2 a2 im3 g3 r3 a3 final
  let path := putFieldsPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+156 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer) ∧
      Ready s q (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+8) (word q.owner)) (ptr s+slot q+16) (q.wire)) (ptr s+slot q+24) (q.flags)) (ptr s+slot q+56) (q.peer)) ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = slot q ∧
      (roll b t path).readReg64 .x6 = ptr s+slot q ∧
      (roll b t path).readReg64 .x7 = ptr s+conn q := by
    simp [path,putFieldsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,row,c,v,im0,g0,im1,g1,r1,a1,im2,g2,r2,a2,im3,g3,r3,a3,final]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (putFieldsPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,putFieldsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,row,c,v,im0,g0,im1,g1,r1,a1,im2,g2,r2,a2,im3,g3,r3,a3,final]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,putFieldsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,y,z,row,c,v,im0,g0,im1,g1,r1,a1,im2,g2,r2,a2,im3,g3,r3,a3,final]

def putWindowsPath : List (Fin 68) := [39,40,41,42,43,44,45,46,47]

theorem putWindows (e : CallBoundary b s q) (d : Live s t (b+156))
    (mem : t.mem = m) (nz : slot q ≠ 0) (f0 : Ready s q m)
    (x : t.readReg64 .x0 = ptr s)
    (z : t.readReg64 .x3 = slot q)
    (row : t.readReg64 .x6 = ptr s+slot q)
    (c : t.readReg64 .x7 = ptr s+conn q) :
    ∃ u, Part b s q (putWindowsPath) t u ∧ Live s u (b+192) ∧ u.mem = Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head) ∧
      Ready s q (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head)) ∧
      u.readReg64 .x0 = ptr s ∧
      u.readReg64 .x3 = slot q ∧
      u.readReg64 .x7 = ptr s+conn q ∧
      u.readReg64 .x4 = q.head := by
  have stack := d.sp
  have fp := d.fp
  have a := spAlignedOf t (by rw [d.sp]; have := e.stackAlignment; unfold frame; bv_omega)
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
      i ≠ j := by intro eq; subst i; omega
  have h4 := f0
  have im4 := loaded e (allChanges h4.st)
  have g4 := (rowGrant e h4.st nz 64 (by decide)).2
  have h5 := h4.store e nz 64 (by decide) (262144)
  have im5 := loaded e (allChanges h5.st)
  have g5 := (rowGrant e h5.st nz 72 (by decide)).2
  have h6 := h5.store e nz 72 (by decide) (262144)
  have im6 := loaded e (allChanges h6.st)
  have g6 := (rowGrant e h6.st nz 88 (by decide)).2
  have h7 := h6.store e nz 88 (by decide) (-1)
  have im7 := loaded e (allChanges h7.st)
  have g7 := (rowGrant e h7.st nz 96 (by decide)).2
  have h8 := h7.store e nz 96 (by decide) (-1)
  have im8 := loaded e (allChanges h8.st)
  have g8 := (rowGrant e h8.st nz 120 (by decide)).2
  have h9 := h8.store e nz 120 (by decide) (-1)
  have im9 := loaded e (allChanges h9.st)
  have g9 := (rowGrant e h9.st nz 112 (by decide)).2
  have r9 := (ownerGrant e h9.st 1520 (by decide)).1
  have a9 := (h9.ownerRead e 1520 (by decide)).trans e.fields.head
  have h10 := h9.store e nz 112 (by decide) (q.head)
  have final := h10
  simp [State.spAligned,stack,word,ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
    State.readReg64,RegFile.read,Reg.x29,Reg.lr] at fp a x z row c im4 g4 im5 g5 im6 g6 im7 g7 im8 g8 im9 g9 r9 a9 final
  let path := putWindowsPath
  have loc : Located b t path ∧ trace b t path = path.map (event b s q) ∧
      (roll b t path).pc = b+192 ∧ (roll b t path).status = .Running ∧
      (roll b t path).sp = frame s ∧ (roll b t path).readReg64 .x29 = frame s ∧
      (roll b t path).mem = Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head) ∧
      Ready s q (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (m) (ptr s+slot q+64) (262144)) (ptr s+slot q+72) (262144)) (ptr s+slot q+88) (-1)) (ptr s+slot q+96) (-1)) (ptr s+slot q+120) (-1)) (ptr s+slot q+112) (q.head)) ∧
      (roll b t path).readReg64 .x0 = ptr s ∧
      (roll b t path).readReg64 .x3 = slot q ∧
      (roll b t path).readReg64 .x7 = ptr s+conn q ∧
      (roll b t path).readReg64 .x4 = q.head := by
    simp [path,putWindowsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,row,c,im4,g4,im5,g5,im6,g6,im7,g7,im8,g8,im9,g9,r9,a9,final]
  obtain ⟨run,tr,pc,live,sp,fp',args⟩ := loc
  refine ⟨_,?_,⟨pc,live,sp,fp',?_,?_⟩,args⟩
  · unfold Part
    rw [← show trace b t (putWindowsPath) = _ from tr]
    exact run.run
  · refine Eq.trans ?_ d.env
    simp [ambient,path,putWindowsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,row,c,im4,g4,im5,g5,im6,g6,im7,g7,im8,g8,im9,g9,r9,a9,final]
  · intro i hi ha hb hc
    refine Eq.trans ?_ (d.regs i hi ha hb hc)
    simp [ha,hb,hc,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),
      path,putWindowsPath,Located,trace,event,roll,scalar,address,r64,State.setPC,State.setMem,
      State.writeReg64,State.readReg64,State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,
      ptr,arg,out,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      d.pc,d.running,stack,fp,mem,logic,State.spAligned,word,
      show frame s + 16#64 + 8#64 = frame s + 24#64 by bv_omega,

      a,x,z,row,c,im4,g4,im5,g5,im6,g6,im7,g7,im8,g8,im9,g9,r9,a9,final]


end Libp2p.StreamNew.ARM64
