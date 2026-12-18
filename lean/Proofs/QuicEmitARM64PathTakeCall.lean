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

theorem step_takeCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.takeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room ≤ 40 ∧ (writing q c h).enough := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  obtain ⟨status,receipt⟩ := ans
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have headAt := md.head
  obtain ⟨headEq,headNe,head8,head16⟩ := headFacts valid queue
  have space : 32 ≤ c.room.toNat := by
    have he : 40 < c.room.toNat := ok1
    omega
  have nonzero := recordNonzero valid (by omega) e.stateSpan
  have whereAt := receipt ok2
  obtain ⟨shift0,payload⟩ := payloadMask valid e.align
  have grant0 := changeAll.2.1 _ _ (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have grant1 := changeAll.2.1 _ _ (e.stack 112 (by decide)).1
  have grant2 := (changeAll.2.2.1 _ 8).trans (e.stateRights _ (recordField valid 16 (by decide) (by omega)).2).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) := st.word (stateWord s q (q.events+(c.pos+16)) (recordField valid 16 (by decide) (by omega)))
  have image1 := loaded e (allChanges stable1)
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stateRights _ (recordField valid 24 (by decide) (by omega)).2).2
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) := stable1.word (stateWord s q (q.events+(c.pos+24)) (recordField valid 24 (by decide) (by omega)))
  have image2 := loaded e (allChanges stable2)
  have grant4 := (allChanges stable2).2.1 _ _ (e.stateRights _ (streamField q 88 (by decide) (by decide)).2).1
  have skip1 := stateOther e (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (amount q c h) (q.slot+88) (q.events+(c.pos+24)) (streamField q 88 (by decide) (by decide)) (recordField valid 24 (by decide) (by omega)) (.inl (apartHead valid 24))
  have skip2 := stateOther e t.mem q.wire (q.slot+88) (q.events+(c.pos+16)) (streamField q 88 (by decide) (by decide)) (recordField valid 16 (by decide) (by omega)) (.inl (apartHead valid 16))
  have grant5 := ((allChanges stable2).2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) := stable2.word (stackRest s q 96 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant6 := ((allChanges stable2).2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have stable4 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) := stable3.word (stackRest s q 104 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  have grant7 := ((allChanges stable4).2.2.1 _ 8).trans (e.stack 112 (by decide)).2
  have stable5 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) := stable4.word (stackRest s q 112 (by decide) (by decide))
  have image5 := loaded e (allChanges stable5)
  have grant8 := ((allChanges stable4).2.2.1 _ 8).trans (e.stack 120 (by decide)).2
  have stable6 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) (frame s+word 120) 0) := stable5.word (stackRest s q 120 (by decide) (by decide))
  have image6 := loaded e (allChanges stable6)
  have skip3 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) 0 96 120 (by decide) (by decide) (by decide)
  have skip4 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (word q.slot) 96 112 (by decide) (by decide) (by decide)
  have skip5 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (amount q c h) 96 104 (by decide) (by decide) (by decide)
  have skip6 := stored (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset
  have skip7 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) 0 104 120 (by decide) (by decide) (by decide)
  have skip8 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (word q.slot) 104 112 (by decide) (by decide) (by decide)
  have skip9 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)
  have skip10 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) 0 112 120 (by decide) (by decide) (by decide)
  have skip11 := stored (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)
  have skip12 := stored (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) (frame s+word 120) 0
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 status ext headAt headEq headNe nonzero whereAt shift0 payload grant0 offsetAt grant1 grant2 image1 grant3 image2 grant4 skip1 skip2 grant5 image3 grant6 image4 grant7 image5 grant8 image6 skip3 skip4 skip5 skip6 skip7 skip8 skip9 skip10 skip11 skip12
  let y := roll b t (code q ⟨.takeCall h xs,c⟩)
  have test : Located b t (code q ⟨.takeCall h xs,c⟩) ∧
      trace b t (code q ⟨.takeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.takeCall h xs,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.events+(c.pos+16))) q.wire) (ptr s+word (q.events+(c.pos+24))) (amount q c h)) (frame s+word 96) h.heap.offset) (frame s+word 104) (amount q c h)) (frame s+word 112) (word q.slot)) (frame s+word 120) 0) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h))) (Memory.read64 y.mem) (second (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (writing q c h) (take q c h)))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,Args,packed,removeBase,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,status,ext,headAt,headEq,headNe,nonzero,whereAt,shift0,payload,grant0,offsetAt,grant1,grant2,image1,grant3,image2,grant4,skip1,skip2,grant5,image3,grant6,image4,grant7,image5,grant8,image6,skip3,skip4,skip5,skip6,skip7,skip8,skip9,skip10,skip11,skip12]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.takeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable6
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.consume (writing q c h) (take q c h)) ok rfl]
    simpa only [edits,setup,writer,Addresses.stream,Addresses.pos,Addresses.events,buffers,word,BitVec.ofNat_add,BitVec.add_assoc] using ((((((agree.word (ptr s+word (q.events+(c.pos+16))) q.wire).word (ptr s+word (q.events+(c.pos+24))) (amount q c h)).localStore (privateOf (stackStore s 96 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 104 (by decide))) (amount q c h)).localStore (privateOf (stackStore s 112 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 120 (by decide))) 0)
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (writing q c h) (take q c h))) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.ARM64
