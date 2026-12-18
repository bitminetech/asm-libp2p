import Proofs.MplexEmitDecimal
import Proofs.MplexEmitARM64Loop
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

@[local simp] private theorem sc36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base (4*(36+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x9 / r64 s .x12)) := rfl
@[local simp] private theorem sc37 (base : Word) (s : State) : scalar base s 37 = (
    let next := address base (4*(37+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x13 (r64 s .x9 - r64 s .x11 * r64 s .x12)) := rfl
@[local simp] private theorem sc38 (base : Word) (s : State) : scalar base s 38 = (
    let next := address base (4*(38+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x13 (r64 s .x13 + 0x30)) := rfl
@[local simp] private theorem sc39 (base : Word) (s : State) : scalar base s 39 = (
    let next := address base (4*(39+1))
    (s.setMem (s.mem.write8 (r64 s .x14 + r64 s .x26) ((r64 s .x13).setWidth 8))).setPC next) := rfl
@[local simp] private theorem sc40 (base : Word) (s : State) : scalar base s 40 = (
    let next := address base (4*(40+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (r64 s .x26 + 0x1)) := rfl
@[local simp] private theorem sc41 (base : Word) (s : State) : scalar base s 41 = (
    let next := address base (4*(41+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x11)) := rfl
@[local simp] private theorem sc42 (base : Word) (s : State) : scalar base s 42 = (
    let next := address base (4*(42+1))
    if r64 s .x9 ≠ 0 then s.setPC (base+144) else s.setPC next) := rfl

def atDigit (b : Word) (s : State) (q : Request) (c : Cursor)
    (done : Bool) (j : Nat) (v : Word) (t : State) :=
  t.pc = (if done then b+172 else b+144) ∧ Carry s q c t ∧
  t.readReg64 .x21 = (buffers s).pos q c ∧ t.readReg64 .x25 = 0 ∧
  t.readReg64 .x26 = word j ∧ t.readReg64 .x9 = v ∧ t.readReg64 .x12 = 10 ∧
  t.readReg64 .x14 = frame s+96

theorem digitStep (e : Boundary b s q initial) (c : Cursor)
    (a : Word) (j : Nat) (v : Word) (bound : j < 20)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : atDigit b s q c false j v t) :
    ∃ y, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c a (frame s+96+word j) [36, 37, 38, 39, 40, 41, 42]) y ∧
      y.mem = Memory.write8 t.mem (frame s+96+word j) (decimal v) ∧ Stable (rest s q) (spills s) y.mem ∧
      atDigit b s q c (decide (v/10 = 0)) (j+1) (v/10) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,count,value,ten,digitBase⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have grant := (changeAll.2.2.1 _ 1).trans (e.stackByte (96+j) (by omega)).2
  have loc : rest s q (frame s+96+word j) := .inl ⟨⟨j,by omega⟩,rfl⟩
  have st' : Stable (rest s q) (spills s) (Memory.write8 t.mem (frame s+96+word j) (decimal v)) := ChunkTake.ARM64.byteStable st loc (decimal v)
  have image := loaded e (allChanges st')
  have modEq : v % 10#64 = v - v / 10#64 * 10#64 := (decimalDigit v).symm
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,decimal] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im grant image pos kind count value ten digitBase aligned running
  let y := roll b t [36, 37, 38, 39, 40, 41, 42]
  have check : ∀ y : State, y = roll b t [36, 37, 38, 39, 40, 41, 42] →
      Located b t [36, 37, 38, 39, 40, 41, 42] ∧ trace b t [36, 37, 38, 39, 40, 41, 42] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c a (frame s+96+word j) [36, 37, 38, 39, 40, 41, 42] ∧
      y.mem = Memory.write8 t.mem (frame s+96+word j) (decimal v) ∧ atDigit b s q c (decide (v/10 = 0)) (j+1) (v/10) y := by
    intro y hy
    by_cases hz : v/10#64 = 0#64 <;>
      (simp [modEq,hz] at image <;> skip) <;>
      simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atDigit,kept,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,decimal,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,modEq,extendVal,hz,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,grant,image,pos,kind,count,value,ten,digitBase,aligned,running]
  obtain ⟨loc,tr,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run
  · rw [mem]; exact st'

end Libp2p.MplexEmit.ARM64
