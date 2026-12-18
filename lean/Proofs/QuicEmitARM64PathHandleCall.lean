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

theorem step_handleCall (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.handleCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : (opening c).enough := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨status,receipt⟩ := ans
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have space : 32 ≤ c.room.toNat := reserveSize valid (r:=(opening c)) rfl testOk
  have nonzero := recordNonzero valid (by omega) e.stateSpan
  have whereAt := receipt testOk
  have grant0 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have grant1 := changeAll.2.1 _ _ (e.stack 112 (by decide)).1
  have grant2 := (changeAll.2.2.1 _ 8).trans (e.stateRights _ (recordField valid 16 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) := st.word (stateWord s q (q.events+(c.pos+16)) (recordField valid 16 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 96) (word q.slot)) := stable1.word (stackRest s q 96 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have skip1 := stored (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 96) (word q.slot)
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk status nonzero whereAt grant0 offsetAt grant1 grant2 image1 grant3 image2 skip1
  let y := roll b t (code q ⟨.handleCall,c⟩)
  have test : Located b t (code q ⟨.handleCall,c⟩) ∧
      trace b t (code q ⟨.handleCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.handleCall,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.conn) (frame s+word 96) (word q.slot)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.handleCall,c⟩) ∧
      Args (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle)) y ∧ packed (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle)) (Memory.read64 y.mem) (second (instanceAt b s q ⟨.handleCall,c⟩ (Job.handle))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,Args,packed,removeBase,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,status,nonzero,whereAt,grant0,offsetAt,grant1,grant2,image1,grant3,image2,skip1]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.handleCall,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable2
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.handleCall,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.handle) ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using ((agree.word (ptr s+word (q.events+(c.pos+16))) q.conn).localStore (privateOf (stackStore s 96 (by decide))) (word q.slot))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.handle)) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.ARM64
