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

theorem step_start (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.start,c⟩ := by
  intro rs path ok t inv
  obtain ⟨rfl,rfl,equal⟩ := inv
  change c = initial at equal
  subst c
  obtain ⟨conn,slot,flags,wire⟩ := starting e
  have pc := e.start
  have live := e.running
  have im := e.code
  have align := spAlignedOf s e.stackAlignment
  have subAlign := spAlignedOf {s with sp := frame s} (by
    change (frame s).toNat % 16 = 0
    have := e.stackAlignment
    unfold frame; bv_omega)
  have grant0 := (e.stack 0 (by decide)).2
  have spilled0 : Stable (scratch s) s.mem (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) := (Stable.refl (scratch s) s.mem).word (stackStore s 0 (by decide))
  have grant1 := (e.stack 8 (by decide)).2
  have spilled1 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) := spilled0.word (stackStore s 8 (by decide))
  have image1 := loaded e (widen spilled1 (fun _ h => .inl h))
  have grant2 := (spilled1.2.2.1 _ 8).trans (e.stack 16 (by decide)).2
  have spilled2 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) := spilled1.word (stackStore s 16 (by decide))
  have grant3 := (spilled1.2.2.1 _ 8).trans (e.stack 24 (by decide)).2
  have spilled3 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) := spilled2.word (stackStore s 24 (by decide))
  have image3 := loaded e (widen spilled3 (fun _ h => .inl h))
  have grant4 := (spilled3.2.2.1 _ 8).trans (e.stack 32 (by decide)).2
  have spilled4 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) := spilled3.word (stackStore s 32 (by decide))
  have grant5 := (spilled3.2.2.1 _ 8).trans (e.stack 40 (by decide)).2
  have spilled5 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) := spilled4.word (stackStore s 40 (by decide))
  have image5 := loaded e (widen spilled5 (fun _ h => .inl h))
  have grant6 := (spilled5.2.2.1 _ 8).trans (e.stack 48 (by decide)).2
  have spilled6 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) := spilled5.word (stackStore s 48 (by decide))
  have grant7 := (spilled5.2.2.1 _ 8).trans (e.stack 56 (by decide)).2
  have spilled7 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) (frame s+word 56) (s.readReg64 (.gpr 24))) := spilled6.word (stackStore s 56 (by decide))
  have image7 := loaded e (widen spilled7 (fun _ h => .inl h))
  have grant8 := (spilled7.2.2.1 _ 8).trans (e.stack 64 (by decide)).2
  have spilled8 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) (frame s+word 56) (s.readReg64 (.gpr 24))) (frame s+word 64) (s.readReg64 (.gpr 25))) := spilled7.word (stackStore s 64 (by decide))
  have grant9 := (spilled7.2.2.1 _ 8).trans (e.stack 72 (by decide)).2
  have spilled9 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) (frame s+word 56) (s.readReg64 (.gpr 24))) (frame s+word 64) (s.readReg64 (.gpr 25))) (frame s+word 72) (s.readReg64 (.gpr 26))) := spilled8.word (stackStore s 72 (by decide))
  have image9 := loaded e (widen spilled9 (fun _ h => .inl h))
  have grant10 := (spilled9.2.2.1 _ 8).trans (e.stack 80 (by decide)).2
  have spilled10 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) (frame s+word 56) (s.readReg64 (.gpr 24))) (frame s+word 64) (s.readReg64 (.gpr 25))) (frame s+word 72) (s.readReg64 (.gpr 26))) (frame s+word 80) (s.readReg64 (.gpr 27))) := spilled9.word (stackStore s 80 (by decide))
  have grant11 := (spilled9.2.2.1 _ 8).trans (e.stack 88 (by decide)).2
  have spilled11 : Stable (scratch s) s.mem (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 s.mem (frame s+word 0) (s.readReg64 (.gpr 29))) (frame s+word 8) (s.readReg64 (.gpr 30))) (frame s+word 16) (s.readReg64 (.gpr 19))) (frame s+word 24) (s.readReg64 (.gpr 20))) (frame s+word 32) (s.readReg64 (.gpr 21))) (frame s+word 40) (s.readReg64 (.gpr 22))) (frame s+word 48) (s.readReg64 (.gpr 23))) (frame s+word 56) (s.readReg64 (.gpr 24))) (frame s+word 64) (s.readReg64 (.gpr 25))) (frame s+word 72) (s.readReg64 (.gpr 26))) (frame s+word 80) (s.readReg64 (.gpr 27))) (frame s+word 88) (s.readReg64 (.gpr 28))) := spilled10.word (stackStore s 88 (by decide))
  have image11 := loaded e (widen spilled11 (fun _ h => .inl h))
  have input1 := spilled11.2.1 _ _ e.inputRead.1
  have input2 := spilled11.2.1 _ _ e.inputRead.2
  have state16 := spilled11.2.1 _ _ (e.stateRights _ (streamField q 16 (by decide) (by decide)).2).1
  have state24 := spilled11.2.1 _ _ (e.stateRights _ (streamField q 24 (by decide) (by decide)).2).1
  simp [word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,frame,spills] at conn slot flags wire pc live im align subAlign grant0 grant1 image1 grant2 grant3 image3 grant4 grant5 image5 grant6 grant7 image7 grant8 grant9 image9 grant10 grant11 image11 input1 input2 state16 state24
  let y := roll b s (code q ⟨.start,initial⟩)
  have test : Located b s (code q ⟨.start,initial⟩) ∧
      trace b s (code q ⟨.start,initial⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.start,initial⟩ ∧
      y.mem = (spills s) ∧
      Control b s q (Edge.dst q ⟨.start,initial⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,QReset.status,QEvent.status,
      word,ptr,dst,arg,buffers,Addresses.stream,Addresses.pos,Addresses.events,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      extra,answer,opened,bump,afterWrite,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,frame,spills,
      conn,slot,flags,wire,pc,live,im,align,subAlign,grant0,grant1,image1,grant2,grant3,image3,grant4,grant5,image5,grant6,grant7,image7,grant8,grant9,image9,grant10,grant11,image11,input1,input2,state16,state24]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b s (traceAt b (ptr s) (frame s) (arg s) (dst s) q ⟨.start,initial⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact Stable.refl _ _
  · rw [mem]; exact sameCells (spilled s)

end Libp2p.QuicEmit.ARM64
