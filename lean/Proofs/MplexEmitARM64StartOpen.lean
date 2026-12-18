import Proofs.MplexEmitARM64Format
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

@[local simp] private theorem sc26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base (4*(26+1))
    (s.setPState (logic (r64 s .x23 &&& 0x2))).setPC next) := rfl
@[local simp] private theorem sc27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base (4*(27+1))
    if s.pstate.z then s.setPC (base+176) else s.setPC next) := rfl
@[local simp] private theorem sc28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base (4*(28+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base (4*(29+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0x30))).setPC next) := rfl
@[local simp] private theorem sc30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base (4*(30+1))
    if !s.pstate.c then s.setPC (base+524) else s.setPC next) := rfl
@[local simp] private theorem sc31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base (4*(31+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x25 (0x0)) := rfl
@[local simp] private theorem sc32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base (4*(32+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (0x0)) := rfl
@[local simp] private theorem sc33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base (4*(33+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x24)) := rfl
@[local simp] private theorem sc34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base (4*(34+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x12 (0xa)) := rfl
@[local simp] private theorem sc35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base (4*(35+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x14 (s.sp + 0x60)) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]

theorem startOpen (e : Boundary b s q initial) (c : Cursor)
    (ok : (⟨.openCall,c⟩ : Edge).ok q)
    (inv : Inv b s q initial rs ⟨.syn,c⟩ t) :
    ∃ y, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) y ∧
      DigitsInv b s q c (model s q rs ⟨.syn,c⟩) false 0 q.id y := by
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : bit c.flags 2 ∧ ¬c.room q < 48 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 48 := ok.2
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 difference roomNat
  let y := roll b t (code q ⟨.openCall,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.openCall,c⟩) →
      Located b t (code q ⟨.openCall,c⟩) ∧
      trace b t (code q ⟨.openCall,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35] ∧
      y.mem = t.mem ∧
      atDigit b s q c false 0 q.id y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,atDigit,Carry,Nat.not_lt.mpr roomNat,
      conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,difference,roomNat]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,run,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem]; exact agree

end Libp2p.MplexEmit.ARM64
