import Proofs.QuicEmitARM64Words
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

theorem step_closeDone (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.closeDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : (closing c).enough := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨status,receipt⟩ := ans
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have space : 24 ≤ c.room.toNat := reserveSize valid (r:=(closing c)) rfl testOk
  have nonzero := recordNonzero valid (by omega) e.stateSpan
  have whereAt := receipt testOk
  have grant0 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have grant1 := changeAll.2.1 _ _ (e.stack 112 (by decide)).1
  have grant2 := (changeAll.2.2.1 _ 8).trans (e.stateRights _ (recordField valid 16 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) := st.word (stateWord s q (q.events+(c.pos+16)) (recordField valid 16 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk status nonzero whereAt grant0 offsetAt grant1 grant2 image1
  let y := roll b t (code q ⟨.closeDone,c⟩)
  have test : Located b t (code q ⟨.closeDone,c⟩) ∧
      trace b t (code q ⟨.closeDone,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.closeDone,c⟩ ∧
      y.mem = (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) ∧
      Control b s q (Edge.dst q ⟨.closeDone,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,Args,packed,removeBase,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,status,nonzero,whereAt,grant0,offsetAt,grant1,grant2,image1]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.closeDone,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact stable1
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using (agree.word (ptr s+word (q.events+(c.pos+16))) q.wire)

end Libp2p.QuicEmit.ARM64
