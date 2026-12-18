import Proofs.MplexEmitARM64Wire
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

@[local simp] private theorem sc99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base (4*(99+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 (r64 s .x0)) := rfl
@[local simp] private theorem sc100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base (4*(100+1))
    if r64 s .x25 = 0 then s.setPC (base+428) else s.setPC next) := rfl
@[local simp] private theorem sc101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base (4*(101+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (0x3))).setPC next) := rfl
@[local simp] private theorem sc102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base (4*(102+1))
    if !s.pstate.c then s.setPC (base+456) else s.setPC next) := rfl
@[local simp] private theorem sc103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base (4*(103+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x25) (0x5))).setPC next) := rfl
@[local simp] private theorem sc104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base (4*(104+1))
    if !s.pstate.c then s.setPC (base+516) else s.setPC next) := rfl
@[local simp] private theorem sc105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base (4*(105+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x23 (r64 s .x23 ||| 0x100)) := rfl
@[local simp] private theorem sc106 (base : Word) (s : State) : scalar base s 106 = (
    s.setPC (base+524)) := rfl

private def code : List (Fin 142) := [99, 100, 101, 102, 103, 104, 105, 106]

private theorem finishWire (e : Boundary b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : afterWire s q c (resetHeader c) (b+396) ((buffers s).pos q c + Header.size q (resetHeader c)) t) :
    ∃ y, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 code) y ∧
      y.mem = t.mem ∧ Stable (rest s q) (spills s) y.mem ∧
      Control b s q (Edge.dst q ⟨.resetDone,c⟩) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,out⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,side,resetHeader,closeHeader,dataHeader,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc out im pos kind len aligned running
  let y := roll b t code
  have check : ∀ y : State, y = roll b t code →
      Located b t code ∧ trace b t code = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 code ∧
      y.mem = t.mem ∧ Control b s q (Edge.dst q ⟨.resetDone,c⟩) y := by
    intro y hy
    rcases sideCases c.flags with bit0 | bit0 <;>
      simp (config := { implicitDefEqProofs := false }) [hy,event,block,code,trace,Located,roll,Control,registers,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,side,resetHeader,closeHeader,dataHeader,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,bit0,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,out,im,pos,kind,len,aligned,running]
  obtain ⟨loc,tr,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run
  · rw [mem]; exact st

theorem step_resetDone (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.resetDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,pc,sp,live,keep,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,kind,len⟩,ans⟩ := inv
  have valid : Ready q c := e.valid _ _ path
  have room : ¬c.room q < 16 := ok
  have fit : (c.pos q).toNat + (Header.bytes q (resetHeader c)).length ≤ span q := by
    have := fitsSpace valid
    have size := headerBound q (resetHeader c) (by change 0 ≤ 65535; decide)
    have lim : ¬(c.room q).toNat < 16 := room
    omega
  have ctl : beforeWire s q c (resetHeader c) (b+344) t :=
    ⟨pc,⟨sp,live,keep,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len⟩
  obtain ⟨saved,keyData,lenData⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e c (resetHeader c) fit st ctl saved keyData lenData
  obtain ⟨y,tail,ym,sy,post⟩ := finishWire e c sv ctrl
  refine ⟨y,⟨y,first.append tail,rfl⟩,sy,?_,post⟩
  rw [ym,vm,modelMove s q _ _ ok rfl]
  have same := agree.bytesAt ((buffers s).pos q c) (Header.bytes q (resetHeader c))
  exact same

end Libp2p.MplexEmit.ARM64
