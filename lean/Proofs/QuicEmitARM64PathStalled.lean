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

theorem step_stalled (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.stalled h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : q.window ≤ c.flight := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have headAt := md.head
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have flight := md.flight
  have window := md.window
  have grant0 := changeAll.2.1 _ _ (e.stateRights _ (streamField q 88 (by decide) (by decide)).2).1
  have grant1 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1288 (by decide) (by decide)).2).1
  have grant2 := changeAll.2.1 _ _ (e.stateRights _ (streamField q 360 (by decide) (by decide)).2).1
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt headEq headNe flight window grant0 grant1 grant2
  let y := roll b t (code q ⟨.stalled h xs,c⟩)
  have test : Located b t (code q ⟨.stalled h xs,c⟩) ∧
      trace b t (code q ⟨.stalled h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.stalled h xs,c⟩ ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.stalled h xs,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,belowEq,select,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,headAt,headEq,headNe,flight,window,grant0,grant1,grant2]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.stalled h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.QuicEmit.ARM64
