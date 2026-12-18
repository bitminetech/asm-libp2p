import Proofs.MplexEmitARM64Copy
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

def beforeWire (s : State) (q : Request) (c : Cursor) (h : Header) (loc : Word) (t : State) :=
  t.pc = loc ∧ Carry s q c t ∧
  t.readReg64 .x21 = (buffers s).pos q c ∧ t.readReg64 .x25 = h.kind ∧
  t.readReg64 .x26 = h.length

def afterWire (s : State) (q : Request) (c : Cursor) (h : Header) (loc out : Word) (t : State) :=
  t.pc = loc ∧ Carry s q c t ∧
  t.readReg64 .x21 = (buffers s).pos q c ∧ t.readReg64 .x25 = h.kind ∧
  t.readReg64 .x26 = h.length ∧ t.readReg64 .x0 = out

@[local simp] private theorem sc86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base (4*(86+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 192) := rfl
@[local simp] private theorem sc87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base (4*(87+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 144) := rfl
@[local simp] private theorem sc88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base (4*(88+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (s.sp + 0x98)) := rfl

theorem loadKey (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (len0 : Nat) (st : Stable (rest s q) (spills s) t.mem)
    (ctl : beforeWire s q c h (b+344) t)
    (saved : Memory.read64 t.mem (frame s+192) = (buffers s).pos q c)
    (count : Memory.read64 t.mem (frame s+144) = word len0) :
    ∃ u, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [86, 87, 88]) u ∧ u.mem = t.mem ∧
      atKey s q c h (b+356) (frame s+152) ((buffers s).pos q c) len0 u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len⟩ := ctl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have grant := changeAll.2.1 _ _ (e.stack 144 (by decide)).1
  have old := changeAll.2.1 _ _ (e.stack 192 (by decide)).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im count pos kind len aligned running saved grant old
  let y := roll b t [86, 87, 88]
  have check : ∀ y : State, y = roll b t [86, 87, 88] →
      Located b t [86, 87, 88] ∧ trace b t [86, 87, 88] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [86, 87, 88] ∧
      y.mem = t.mem ∧ atKey s q c h (b+356) (frame s+152) ((buffers s).pos q c) len0 y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atKey,Carry,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,count,pos,kind,len,aligned,running,saved,grant,old]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run

@[local simp] private theorem sc93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base (4*(93+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x1 s.sp 168) := rfl
@[local simp] private theorem sc94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base (4*(94+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (s.sp + 0xb0)) := rfl

theorem loadLen (e : Boundary b s q initial) (c : Cursor) (h : Header)
    (out : Word) (len0 : Nat) (st : Stable (rest s q) (spills s) t.mem)
    (ctl : afterWire s q c h (b+372) out t)
    (count : Memory.read64 t.mem (frame s+168) = word len0) :
    ∃ u, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [93, 94]) u ∧ u.mem = t.mem ∧
      atLen s q c h (b+380) (frame s+176) out len0 u := by
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,dest⟩ := ctl
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have grant := changeAll.2.1 _ _ (e.stack 168 (by decide)).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im count pos kind len aligned running dest grant
  let y := roll b t [93, 94]
  have check : ∀ y : State, y = roll b t [93, 94] →
      Located b t [93, 94] ∧ trace b t [93, 94] = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [93, 94] ∧
      y.mem = t.mem ∧ atLen s q c h (b+380) (frame s+176) out len0 y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,event,block,trace,Located,roll,atLen,Carry,kept,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,count,pos,kind,len,aligned,running,dest,grant]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  refine ⟨y,?_,mem,ctrl⟩
  rw [← tr]
  exact loc.run


end Libp2p.MplexEmit.ARM64
