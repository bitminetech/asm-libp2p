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

@[local simp] private theorem sc0 (base : Word) (s : State) : scalar base s 0 = (
    let next := address base (4*(0+1))
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
    ((s.setMem pair).writeReg64 .sp f).setPC next) := rfl
@[local simp] private theorem sc1 (base : Word) (s : State) : scalar base s 1 = (
    let next := address base (4*(1+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write (.gpr 29) s.sp) := rfl
@[local simp] private theorem sc2 (base : Word) (s : State) : scalar base s 2 = (
    let next := address base (4*(2+1))
    (s.setMem ((s.mem.write64 (address s.sp 16) (r64 s .x19)).write64 (address s.sp 24) (r64 s .x20))).setPC next) := rfl
@[local simp] private theorem sc3 (base : Word) (s : State) : scalar base s 3 = (
    let next := address base (4*(3+1))
    (s.setMem ((s.mem.write64 (address s.sp 32) (r64 s .x21)).write64 (address s.sp 40) (r64 s .x22))).setPC next) := rfl
@[local simp] private theorem sc4 (base : Word) (s : State) : scalar base s 4 = (
    let next := address base (4*(4+1))
    (s.setMem ((s.mem.write64 (address s.sp 48) (r64 s .x23)).write64 (address s.sp 56) (r64 s .x24))).setPC next) := rfl
@[local simp] private theorem sc5 (base : Word) (s : State) : scalar base s 5 = (
    let next := address base (4*(5+1))
    (s.setMem ((s.mem.write64 (address s.sp 64) (r64 s .x25)).write64 (address s.sp 72) (r64 s .x26))).setPC next) := rfl
@[local simp] private theorem sc6 (base : Word) (s : State) : scalar base s 6 = (
    let next := address base (4*(6+1))
    (s.setMem ((s.mem.write64 (address s.sp 80) (r64 s .x27)).write64 (address s.sp 88) (r64 s .x28))).setPC next) := rfl
@[local simp] private theorem sc7 (base : Word) (s : State) : scalar base s 7 = (
    let next := address base (4*(7+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x27 (r64 s .x0)) := rfl
@[local simp] private theorem sc8 (base : Word) (s : State) : scalar base s 8 = (
    let next := address base (4*(8+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x28 (r64 s .x3)) := rfl
@[local simp] private theorem sc9 (base : Word) (s : State) : scalar base s 9 = (
    let next := address base (4*(9+1))
    ((s.writeReg64 .x19 (s.mem.read64 (address (r64 s .x1) 0))).writeReg64 .x20 (s.mem.read64 (address (r64 s .x1) 8))).setPC next) := rfl
@[local simp] private theorem sc10 (base : Word) (s : State) : scalar base s 10 = (
    let next := address base (4*(10+1))
    ((s.writeReg64 .x26 (s.mem.read64 (address (r64 s .x1) 16))).writeReg64 .x22 (s.mem.read64 (address (r64 s .x1) 24))).setPC next) := rfl
@[local simp] private theorem sc11 (base : Word) (s : State) : scalar base s 11 = (
    let next := address base (4*(11+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x19 (r64 s .x27 + r64 s .x19)) := rfl
@[local simp] private theorem sc12 (base : Word) (s : State) : scalar base s 12 = (
    let next := address base (4*(12+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x20 (r64 s .x27 + r64 s .x20)) := rfl
@[local simp] private theorem sc13 (base : Word) (s : State) : scalar base s 13 = (
    let next := address base (4*(13+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 (r64 s .x2 + r64 s .x26)) := rfl
@[local simp] private theorem sc14 (base : Word) (s : State) : scalar base s 14 = (
    let next := address base (4*(14+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (r64 s .x21)) := rfl
@[local simp] private theorem sc15 (base : Word) (s : State) : scalar base s 15 = (
    let next := address base (4*(15+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x22 (r64 s .x21 + r64 s .x22)) := rfl
@[local simp] private theorem sc16 (base : Word) (s : State) : scalar base s 16 = (
    let next := address base (4*(16+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x23 (r64 s .x20) 24) := rfl
@[local simp] private theorem sc17 (base : Word) (s : State) : scalar base s 17 = (
    let next := address base (4*(17+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x24 (r64 s .x20) 16) := rfl

theorem step_start (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.start,c⟩ := by
  intro rs path ok t inv
  obtain ⟨rfl,rfl,equal⟩ := inv
  change c = initial at equal
  subst c
  obtain ⟨conn,slot,skip,capacity,flags,wire⟩ := starting e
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
  have zero := e.zero
  have valid := e.valid _ _ .start
  have input1 := spilled11.2.1 _ _ e.inputRead.1
  have input2 := spilled11.2.1 _ _ e.inputRead.2.1
  have input3 := spilled11.2.1 _ _ e.inputRead.2.2.1
  have input4 := spilled11.2.1 _ _ e.inputRead.2.2.2
  have state16 := spilled11.2.1 _ _ (e.stateRights _ (streamField valid 16 (by decide) (by decide)).2).1
  have state24 := spilled11.2.1 _ _ (e.stateRights _ (streamField valid 24 (by decide) (by decide)).2).1
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,frame,spills] at conn slot skip capacity flags wire pc live im align subAlign grant0 grant1 image1 grant2 grant3 image3 grant4 grant5 image5 grant6 grant7 image7 grant8 grant9 image9 grant10 grant11 image11 zero input1 input2 input3 input4 state16 state24
  let u := roll b s ([0,1,2,3,4,5,6] : List (Fin 208))
  have checkFrame : ∀ y : State, y = roll b s ([0,1,2,3,4,5,6] : List (Fin 208)) →
      Located b s ([0,1,2,3,4,5,6] : List (Fin 208)) ∧
      trace b s ([0,1,2,3,4,5,6] : List (Fin 208)) = (([0,1,2,3,4,5,6] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) ∧
      y.mem = spills s ∧ kept s y ∧ y.pc = b+28 ∧ y.sp = frame s ∧ y.status = .Running ∧
      y.readReg64 .x0 = ptr s ∧ y.readReg64 .x1 = arg s ∧ y.readReg64 .x2 = dst s ∧
      y.readReg64 .x3 = receipt s ∧ y.readReg64 .x29 = frame s := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,frame,spills,
      conn,slot,skip,capacity,flags,wire,pc,live,im,align,subAlign,grant0,grant1,image1,grant2,grant3,image3,grant4,grant5,image5,grant6,grant7,image7,grant8,grant9,image9,grant10,grant11,image11,zero,input1,input2,input3,input4,state16,state24]
  obtain ⟨loc0,tr0,info⟩ := checkFrame u rfl
  have first : Segment b s (([0,1,2,3,4,5,6] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) u := by
    rw [← tr0]
    exact loc0.run
  have existsMid : ∃ t, Segment b s (([0,1,2,3,4,5,6] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) t ∧
      t.mem = spills s ∧ kept s t ∧ t.pc = b+28 ∧ t.sp = frame s ∧ t.status = .Running ∧
      t.readReg64 .x0 = ptr s ∧ t.readReg64 .x1 = arg s ∧ t.readReg64 .x2 = dst s ∧
      t.readReg64 .x3 = receipt s ∧ t.readReg64 .x29 = frame s := ⟨u,first,info⟩
  obtain ⟨t,lead,mt,⟨a1,a2,a3,a4,a5⟩,pcT,spT,msT,r0,r1,r2,r3,r29⟩ := existsMid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,frame,spills] at mt a1 a2 a3 a4 a5 pcT spT msT r0 r1 r2 r3 r29
  let y := roll b t ([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208))
  have check : ∀ y : State, y = roll b t ([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208)) →
      Located b t ([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208)) ∧
      trace b t ([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208)) = (([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) ∧
      y.mem = (spills s) ∧
      Control b s q (Edge.dst q ⟨.start,initial⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,mt,a1,a2,a3,a4,a5,pcT,spT,msT,r0,r1,r2,r3,r29,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,frame,spills,
      conn,slot,skip,capacity,flags,wire,pc,live,im,align,subAlign,grant0,grant1,image1,grant2,grant3,image3,grant4,grant5,image5,grant6,grant7,image7,grant8,grant9,image9,grant10,grant11,image11,zero,input1,input2,input3,input4,state16,state24]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (([7,8,9,10,11,12,13,14,15,16,17] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q initial)) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,lead.append run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact Stable.refl _ _
  · rw [mem]; exact sameCells (spilled s)

end Libp2p.YamuxEmit.ARM64
