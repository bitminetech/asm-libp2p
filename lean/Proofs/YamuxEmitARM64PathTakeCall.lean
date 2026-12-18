import Proofs.YamuxEmitARM64Words
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

@[local simp] private theorem sc114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base (4*(114+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 88) := rfl
@[local simp] private theorem sc115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base (4*(115+1))
    (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next) := rfl
@[local simp] private theorem sc116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base (4*(116+1))
    if s.pstate.z then s.setPC (base+652) else s.setPC next) := rfl
@[local simp] private theorem sc117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base (4*(117+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x10 (r64 s .x20) 64) := rfl
@[local simp] private theorem sc118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base (4*(118+1))
    if r64 s .x10 = 0 then s.setPC (base+788) else s.setPC next) := rfl
@[local simp] private theorem sc119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base (4*(119+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base (4*(120+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0xd))).setPC next) := rfl
@[local simp] private theorem sc121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base (4*(121+1))
    if !s.pstate.c then s.setPC (base+788) else s.setPC next) := rfl
@[local simp] private theorem sc122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base (4*(122+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x11 - 0xc)) := rfl
@[local simp] private theorem sc123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base (4*(123+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (r64 s .x11))).setPC next) := rfl
@[local simp] private theorem sc124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base (4*(124+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (if !s.pstate.c then r64 s .x10 else r64 s .x11)) := rfl
@[local simp] private theorem sc125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base (4*(125+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x20)) := rfl
@[local simp] private theorem sc126 (base : Word) (s : State) : scalar base s 126 = (
    let next := address base (4*(126+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (r64 s .x21 + 0xc)) := rfl
@[local simp] private theorem sc127 (base : Word) (s : State) : scalar base s 127 = (
    let next := address base (4*(127+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x0) 88) := rfl
@[local simp] private theorem sc128 (base : Word) (s : State) : scalar base s 128 = (
    let next := address base (4*(128+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x0 - r64 s .x27)) := rfl
@[local simp] private theorem sc129 (base : Word) (s : State) : scalar base s 129 = (
    let next := address base (4*(129+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (r64 s .x1 &&& 0x7)) := rfl
@[local simp] private theorem sc130 (base : Word) (s : State) : scalar base s 130 = (
    let next := address base (4*(130+1))
    (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x3)).write64 (address s.sp 104) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base (4*(131+1))
    (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x0)).write64 (address s.sp 120) (r64 s .x4))).setPC next) := rfl
@[local simp] private theorem sc132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base (4*(132+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x1 &&& 0xfffffffffffffff8)) := rfl
@[local simp] private theorem sc133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base (4*(133+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl
@[local simp] private theorem sc134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base (4*(134+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x60)) := rfl
@[local simp] private theorem sc135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base (4*(135+1))
    (s.writeReg64 .lr next).setPC (base-176)) := rfl

private theorem unbase (a b : Word) : a + b - a = b := by bv_omega

theorem step_takeCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.takeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ ¬c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have creditAt := md.credit
  have perm64 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 64 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 13 := ok.2.2
  have offered : (if c.credit < c.room q-12 then c.credit else c.room q-12) = offer q c := rfl
  have shiftEq : (dst s+c.pos q+12) &&& 7 = word (take q c h).shift :=
    bodyShift e.outputAlign
  have fieldHead : (take q c h).heap.offset = h.heap.offset := rfl
  have fieldSlot : (take q c h).slot = q.slot := rfl
  have fieldLimit : (take q c h).limit = offer q c := rfl
  have headPresent := (headFacts valid queue).2.1
  have headSet := (headFacts valid queue).1
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have set96 := stored t.mem (frame s+word 96) h.heap.offset
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 96) h.heap.offset) := st.word (stackRest s q 96 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have skip104x96 := stackOther s (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (offer q c) 96 104 (by decide) (by decide) (by decide)
  have set104 := stored (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) := stable0.word (stackRest s q 104 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 112 (by decide)).2
  have skip112x96 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (word q.slot) 96 112 (by decide) (by decide) (by decide)
  have skip112x104 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (word q.slot) 104 112 (by decide) (by decide) (by decide)
  have set112 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) := stable1.word (stackRest s q 112 (by decide) (by decide))
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 120 (by decide)).2
  have skip120x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (word (take q c h).shift) 96 120 (by decide) (by decide) (by decide)
  have skip120x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (word (take q c h).shift) 104 120 (by decide) (by decide) (by decide)
  have skip120x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (word (take q c h).shift) 112 120 (by decide) (by decide) (by decide)
  have set120 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (frame s+word 120) (word (take q c h).shift)
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (frame s+word 120) (word (take q c h).shift)) := stable2.word (stackRest s q 120 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 headAt perm88 creditAt perm64 headEq difference roomNat offered shiftEq headPresent headSet grant0 set96 grant1 skip104x96 set104 image1 grant2 skip112x96 skip112x104 set112 grant3 skip120x96 skip120x104 skip120x112 set120 image3
  let u := roll b t ([114,115,116,117,118,119,120,121] : List (Fin 208))
  have checku : ∀ y : State, y = roll b t ([114,115,116,117,118,119,120,121] : List (Fin 208)) →
      Located b t ([114,115,116,117,118,119,120,121] : List (Fin 208)) ∧
      trace b t ([114,115,116,117,118,119,120,121] : List (Fin 208)) = (([114,115,116,117,118,119,120,121] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      y.pc = b+488 ∧ y.sp = frame s ∧ y.status = .Running ∧
      y.readReg64 .x10 = c.credit ∧ y.readReg64 .x11 = c.room q ∧
      y.mem = t.mem ∧ kept s y ∧ registers s q y ⟨.loop,c⟩ := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
        address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
        allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,fieldHead,fieldSlot,fieldLimit,unbase,BitVec.ofNat_toNat,HeapFree.word,select,
        conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,headAt,perm88,creditAt,perm64,headEq,difference]
  obtain ⟨loc0,tr0,info⟩ := checku u rfl
  have first : Segment b t (([114,115,116,117,118,119,120,121] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) u := by
    rw [← tr0]
    exact loc0.run
  have existsMid : ∃ v, Segment b t (([114,115,116,117,118,119,120,121] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) v ∧
      v.pc = b+488 ∧ v.sp = frame s ∧ v.status = .Running ∧
      v.readReg64 .x10 = c.credit ∧ v.readReg64 .x11 = c.room q ∧
      v.mem = t.mem ∧ kept s v ∧ registers s q v ⟨.loop,c⟩ := ⟨u,first,info⟩
  obtain ⟨v,lead,pcV,spV,liveV,creditV,roomV,memV,⟨s1,s2,s3,s4,s5⟩,⟨connV,streamV,posV,limitV,flagsV,wireV,startV,stateV,addrV,fpV,_⟩⟩ := existsMid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at pcV spV liveV creditV roomV memV s1 s2 s3 s4 s5 connV streamV posV limitV flagsV wireV startV stateV addrV fpV
  let y := roll b v ([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208))
  have checky : ∀ y : State, y = roll b v ([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208)) →
      Located b v ([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208)) ∧
      trace b v ([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208)) = (([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) h.heap.offset) (frame s+word 104) (offer q c)) (frame s+word 112) (word q.slot)) (frame s+word 120) (word (take q c h).shift)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (c.pos q) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (c.pos q) (take q c h))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.consume (c.pos q) (take q c h)) = .header r → Memory.read64 y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,pcV,spV,liveV,creditV,roomV,memV,s1,s2,s3,s4,s5,connV,streamV,posV,limitV,flagsV,wireV,startV,stateV,addrV,fpV,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
        answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
        address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
        allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,Record.header,opening,YamuxEmit.grant,writing,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,fieldHead,fieldSlot,fieldLimit,unbase,BitVec.ofNat_toNat,HeapFree.word,select,
        conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,headAt,perm88,creditAt,perm64,headEq,difference,roomNat,offered,shiftEq,headPresent,headSet,grant0,set96,grant1,skip104x96,set104,image1,grant2,skip112x96,skip112x104,set112,grant3,skip120x96,skip120x104,skip120x112,set120,image3]
  obtain ⟨loc,tr,mem,ctrl⟩ := checky y rfl
  have run : Segment b v (([122,123,124,125,126,127,128,129,130,131,132,133,134,135] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable3
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact ((((agree.localStore (privateOf (stackStore s 96 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 104 (by decide))) (offer q c)).localStore (privateOf (stackStore s 112 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 120 (by decide))) (word (take q c h).shift))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (c.pos q) (take q c h))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,lead.append run,child⟩,next⟩

end Libp2p.YamuxEmit.ARM64
