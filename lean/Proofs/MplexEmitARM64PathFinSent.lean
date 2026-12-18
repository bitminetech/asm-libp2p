import Proofs.MplexEmitARM64Words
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

@[local simp] private theorem sc60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base (4*(60+1))
    (s.setPState (logic (r64 s .x23 &&& 0x8))).setPC next) := rfl
@[local simp] private theorem sc61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base (4*(61+1))
    if s.pstate.z then s.setPC (base+284) else s.setPC next) := rfl
@[local simp] private theorem sc62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base (4*(62+1))
    (s.setPState (logic (r64 s .x23 &&& 0x10))).setPC next) := rfl
@[local simp] private theorem sc63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base (4*(63+1))
    if !s.pstate.z then s.setPC (base+284) else s.setPC next) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [60, 61, 62, 63]

theorem step_finSent (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.finSent,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : bit c.flags 8 ∧ bit c.flags 16 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2
  let y := roll b t (code q ⟨.finSent,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.finSent,c⟩) →
      Located b t (code q ⟨.finSent,c⟩) ∧
      trace b t (code q ⟨.finSent,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.finSent,c⟩ ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.finSent,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.finSent,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.MplexEmit.ARM64
