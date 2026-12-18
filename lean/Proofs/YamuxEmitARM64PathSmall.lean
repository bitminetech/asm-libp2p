import Proofs.YamuxEmitARM64Words
namespace Libp2p.YamuxEmit.ARM64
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

theorem step_small (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.small,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : c.pending < 65536 := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have pendingAt := md.pending
  have perm80 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 80 (by decide) (by decide)).2).1
  simp [BitVec.lt_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk pendingAt perm80
  have sc82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base (4*(82+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
load .x9 (r64 s .x20) 80) := rfl
  have sc83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base (4*(83+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
(s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (65536))).setPC next) := rfl
  have sc84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base (4*(84+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
if !s.pstate.c then s.setPC (base+456) else s.setPC next) := rfl
  let y := roll b t (code q ⟨.small,c⟩)
  have test : Located b t (code q ⟨.small,c⟩) ∧
      trace b t (code q ⟨.small,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.small,c⟩ ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.small,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      sc82,sc83,sc84,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,pendingAt,perm80]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.small,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.YamuxEmit.ARM64
