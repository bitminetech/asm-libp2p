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

theorem step_returnFull (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.returnFull,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,output,flags,wire,state,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have valid : Ready q c := e.valid _ _ path
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stateRights _ (streamField q 24 (by decide) (by decide)).2).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) := st.word (stateWord s q (q.slot+24) (streamField q 24 (by decide) (by decide)))
  have image1 := loaded e (allChanges stable1)
  have grant1 := ((allChanges stable1).2.2.1 _ 8).trans e.outputWrite
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) (dst s) 1) := stable1.word (fun _ g => Or.inr (Or.inr (Or.inr g)))
  have image2 := loaded e (allChanges stable2)
  have grant2 := (allChanges stable2).2.1 _ _ (e.stack 80 (by decide)).1
  have grant3 := (allChanges stable2).2.1 _ _ (e.stack 88 (by decide)).1
  have grant4 := (allChanges stable2).2.1 _ _ (e.stack 64 (by decide)).1
  have grant5 := (allChanges stable2).2.1 _ _ (e.stack 72 (by decide)).1
  have grant6 := (allChanges stable2).2.1 _ _ (e.stack 48 (by decide)).1
  have grant7 := (allChanges stable2).2.1 _ _ (e.stack 56 (by decide)).1
  have grant8 := (allChanges stable2).2.1 _ _ (e.stack 32 (by decide)).1
  have grant9 := (allChanges stable2).2.1 _ _ (e.stack 40 (by decide)).1
  have grant10 := (allChanges stable2).2.1 _ _ (e.stack 16 (by decide)).1
  have grant11 := (allChanges stable2).2.1 _ _ (e.stack 24 (by decide)).1
  have grant12 := (allChanges stable2).2.1 _ _ (e.stack 0 (by decide)).1
  have grant13 := (allChanges stable2).2.1 _ _ (e.stack 8 (by decide)).1
  obtain ⟨save0,save8,save16,save24,save32,save40,save48,save56,save64,save72,save80,save88⟩ := restored e stable2
  have align := spAlignedOf s e.stackAlignment
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,frame] at conn stream output flags wire state fp pc sp live k1 k2 k3 k4 k5 im aligned running ext grant0 image1 grant1 image2 grant2 grant3 grant4 grant5 grant6 grant7 grant8 grant9 grant10 grant11 grant12 grant13 save0 save8 save16 save24 save32 save40 save48 save56 save64 save72 save80 save88 align
  let y := roll b t (code q ⟨.returnFull,c⟩)
  have test : Located b t (code q ⟨.returnFull,c⟩) ∧
      trace b t (code q ⟨.returnFull,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.returnFull,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) (dst s) 1) ∧
      y.readReg64 .x0 = 0 ∧ ChunkTake.ARM64.Preserved s y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,frame,ChunkTake.ARM64.Preserved,
      conn,stream,output,flags,wire,state,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ext,grant0,image1,grant1,image2,grant2,grant3,grant4,grant5,grant6,grant7,grant8,grant9,grant10,grant11,grant12,grant13,save0,save8,save16,save24,save32,save40,save48,save56,save64,save72,save80,save88,align]
    intro j hj
    have idx : j = 16#5 ∨ j = 17#5 ∨ j = 18#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨ j = 31#5 := by bv_omega
    rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [k2,k3,k4,k5]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.returnFull,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨status,preserved⟩ := ctrl
  refine ⟨y,⟨y,run,rfl⟩,⟨status,preserved,foot (by rw [mem]; exact stable2)⟩,?_⟩
  rw [mem,modelMove s q _ _ ok rfl]
  simpa only [edits,writer,buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using ((agree.word (ptr s+word (q.slot+24)) c.flags).word (dst s) 1)

end Libp2p.QuicEmit.ARM64
