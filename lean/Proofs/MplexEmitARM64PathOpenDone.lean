import Proofs.MplexEmitARM64Send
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
@[local simp] private theorem sc107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base (4*(107+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x14 (s.sp + 0x60)) := rfl
@[local simp] private theorem sc112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base (4*(112+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x23 (r64 s .x23 &&& 0xfffffffffffffffd)) := rfl
@[local simp] private theorem sc113 (base : Word) (s : State) : scalar base s 113 = (
    s.setPC (base+176)) := rfl

private theorem beginName (e : Boundary b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : afterWire s q c (openHeader q) (b+396) ((buffers s).pos q c + Header.size q (openHeader q)) t) :
    ∃ y, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [99, 100, 107]) y ∧
      y.mem = t.mem ∧ Stable (rest s q) (spills s) y.mem ∧
      atName s q c (openHeader q) (b+432) (frame s+96+word (name q).length-1) ((buffers s).pos q c + Header.size q (openHeader q)) (name q).length y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,out⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,openHeader] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im pos kind len out aligned running
  let y := roll b t [99, 100, 107]
  have check : ∀ y : State, y = roll b t [99, 100, 107] →
      Located b t [99, 100, 107] ∧ trace b t [99, 100, 107] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [99, 100, 107] ∧
      y.mem = t.mem ∧ atName s q c (openHeader q) (b+432) (frame s+96+word (name q).length-1) ((buffers s).pos q c + Header.size q (openHeader q)) (name q).length y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,Control,registers,kept,atName,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,openHeader,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,pos,kind,len,out,aligned,running]
  obtain ⟨loc,tr,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run
  · rw [mem]; exact st

private def code : List (Fin 142) := [112, 113]

private theorem endName (e : Boundary b s q initial) (c : Cursor)
    (st : Stable (rest s q) (spills s) t.mem)
    (ctrl : atName s q c (openHeader q) (b+448) (frame s+96+word (name q).length-1-word (name q).length) ((buffers s).pos q c + Header.size q (openHeader q)+word (name q).length) 0 t) :
    ∃ y, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [112, 113]) y ∧
      y.mem = t.mem ∧ Stable (rest s q) (spills s) y.mem ∧
      Control b s q (Edge.dst q ⟨.openDone,c⟩) y := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,baseDigit,out,left⟩ := ctrl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,openHeader] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im baseDigit out left aligned running
  let y := roll b t code
  have check : ∀ y : State, y = roll b t code →
      Located b t code ∧ trace b t code = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [112, 113] ∧
      y.mem = t.mem ∧ Control b s q (Edge.dst q ⟨.openDone,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,code,trace,Located,roll,Control,registers,kept,atName,Carry,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,openHeader,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,baseDigit,out,left,aligned,running]
  obtain ⟨loc,tr,mem,post⟩ := check y rfl
  refine ⟨y,?_,mem,?_,post⟩
  · rw [← tr]
    exact loc.run
  · rw [mem]; exact st

theorem step_openDone (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.openDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,pc,sp,live,keep,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,kind,len⟩,ans⟩ := inv
  have valid : Ready q c := e.valid _ _ path
  have room : ¬c.room q < 48 := ok
  have fit : (c.pos q).toNat + (Header.bytes q (openHeader q)).length ≤ span q := by
    have := fitsSpace valid
    have size := headerBound q (openHeader q) (Nat.le_trans (Nat.le_trans (Nat.mod_le _ _) (nameBound q)) (by decide))
    have lim : ¬(c.room q).toNat < 48 := room
    omega
  have ctl : beforeWire s q c (openHeader q) (b+344) t :=
    ⟨pc,⟨sp,live,keep,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len⟩
  obtain ⟨⟨saved,keyData,lenData⟩ ,names⟩ := ans
  obtain ⟨v,first,vm,sv,ov,ctrl⟩ := runWire e c (openHeader q) fit st ctl saved keyData lenData
  have space : (c.pos q).toNat+48 ≤ span q := by
    have := fitsSpace valid
    have lim : ¬(c.room q).toNat < 48 := room
    omega
  obtain ⟨w,a1,wm,sw,here⟩ := beginName e c sv ctrl
  have ow : Stable (targetBytes s q) t.mem w.mem := by rw [wm]; exact ov
  obtain ⟨u,a2,um,su,ou,last⟩ := sendName e c space sw ow names here
  obtain ⟨y,a3,ym,sy,post⟩ := endName e c su last
  refine ⟨y,⟨y,((first.append a1).append a2).append a3,rfl⟩,sy,?_,post⟩
  rw [ym,um,wm,vm,modelMove s q _ _ ok rfl]
  have same := (agree.bytesAt ((buffers s).pos q c) (Header.bytes q (openHeader q))).bytesAt
    ((buffers s).pos q c + Header.size q (openHeader q)) (name q)
  exact same

end Libp2p.MplexEmit.ARM64
