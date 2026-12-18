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

private theorem choose (a b : Word) :
    (if (VarintLength.ARM64.compareFlags a b).c = false then a else b) = least a b := by
  simpa using select a b

theorem step_roomCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.roomCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬q.window ≤ c.flight := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have branch : (q.window ≤ c.flight) = False := propext (iff_false_intro ok.2)
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have headAt := md.head
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have flight := md.flight
  have window := md.window
  have lenAt := md.length h xs queue
  have sentAt := md.sent h xs queue
  have grant0 := changeAll.2.1 _ _ (e.stateRights _ (streamField q 88 (by decide) (by decide)).2).1
  have grant1 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1288 (by decide) (by decide)).2).1
  have grant2 := changeAll.2.1 _ _ (e.stateRights _ (streamField q 360 (by decide) (by decide)).2).1
  have grant3 := changeAll.2.1 _ _ (e.stateRights _ head8.2).1
  have grant4 := changeAll.2.1 _ _ (e.stateRights _ head16.2).1
  have grant5 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt headEq headNe flight window lenAt sentAt grant0 grant1 grant2 grant3 grant4 grant5 offsetAt
  let y := roll b t (code q ⟨.roomCall h xs,c⟩)
  have test : Located b t (code q ⟨.roomCall h xs,c⟩) ∧
      trace b t (code q ⟨.roomCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.roomCall h xs,c⟩ ∧
      y.mem = t.mem ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.roomCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header)) y ∧ packed (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header)) (Memory.read64 y.mem) (second (instanceAt b s q ⟨.roomCall h xs,c⟩ (Job.room c.header))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,choose,available,amount,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,Args,packed,removeBase,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,branch,headAt,headEq,headNe,flight,window,lenAt,sentAt,grant0,grant1,grant2,grant3,grant4,grant5,offsetAt]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.roomCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact st
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.roomCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.room c.header) ok rfl]
    exact agree
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.room c.header)) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.ARM64
