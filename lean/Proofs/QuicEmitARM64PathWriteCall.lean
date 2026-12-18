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

theorem step_writeCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.writeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room ≤ 40 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have branch : (c.room ≤ 40#64) = False := propext (iff_false_intro ok.2)
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path (by exact True.intro) agree
  have grant0 := changeAll.2.1 _ _ (e.stack 96 (by decide)).1
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 96) 4) := st.word (stackRest s q 96 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := (changeAll.2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 4) (frame s+word 104) ((amount q c h+39) &&& (-8))) := stable1.word (stackRest s q 104 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  have grant3 := (allChanges stable2).2.1 _ _ (e.stateRights _ (stateField q 1504 (by decide) (by decide)).2).1
  have offsetAt := md.offset
  have skip1 := stateSkip e (Memory.write64 t.mem (frame s+word 96) 4) ((amount q c h+39) &&& (-8)) 1504 104 (stateField q 1504 (by decide) (by decide)) (by decide)
  have skip2 := stateSkip e t.mem 4 1504 96 (stateField q 1504 (by decide) (by decide)) (by decide)
  have skip3 := stackOther s (Memory.write64 t.mem (frame s+word 96) 4) ((amount q c h+39) &&& (-8)) 96 104 (by decide) (by decide) (by decide)
  have skip4 := stored t.mem (frame s+word 96) 4
  have skip5 := stored (Memory.write64 t.mem (frame s+word 96) 4) (frame s+word 104) ((amount q c h+39) &&& (-8))
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk ext ans grant0 grant1 image1 grant2 image2 grant3 offsetAt skip1 skip2 skip3 skip4 skip5
  let y := roll b t (code q ⟨.writeCall h xs,c⟩)
  have test : Located b t (code q ⟨.writeCall h xs,c⟩) ∧
      trace b t (code q ⟨.writeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.writeCall h xs,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 4) (frame s+word 104) ((amount q c h+39) &&& (-8))) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.writeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h))) y ∧ packed (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h))) (Memory.read64 y.mem) (second (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.reserve (writing q c h)))) := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,available,amount,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,HeapFree.word,BitVec.ofNat_toNat,QEvent.Reservation.offset,QRoom.headerBytes,Cursor.pos,opening,closing,writing,reset,Invocation.first,Invocation.third,Addresses.body,instanceAt,context,second,third,target,qroomBase,stream_handleBase,chunk_takeBase,qeventBase,qresetBase,take,belowEq,select,choose,available,amount,AllocSlot.ARM64.compare_z,emptyHead,leFlag,ltFlag,Args,packed,removeBase,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,ext,ans,branch,grant0,grant1,image1,grant2,image2,grant3,offsetAt,skip1,skip2,skip3,skip4,skip5]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.writeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable2
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.writeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall s q _ _ (Job.reserve (writing q c h)) ok rfl]
    exact ((agree.localStore (privateOf (stackStore s 96 (by decide))) 4).localStore (privateOf (stackStore s 104 (by decide))) ((amount q c h+39) &&& (-8)))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.reserve (writing q c h))) rfl stableY keptY regsY argsY packY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.QuicEmit.ARM64
