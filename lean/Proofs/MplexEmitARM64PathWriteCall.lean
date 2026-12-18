import Proofs.MplexEmitARM64Words
namespace Libp2p.MplexEmit.ARM64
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

@[local simp] private theorem sc44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base (4*(44+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 88) := rfl
@[local simp] private theorem sc45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base (4*(45+1))
    (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next) := rfl
@[local simp] private theorem sc46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base (4*(46+1))
    if s.pstate.z then s.setPC (base+240) else s.setPC next) := rfl
@[local simp] private theorem sc47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base (4*(47+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base (4*(48+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0x11))).setPC next) := rfl
@[local simp] private theorem sc49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base (4*(49+1))
    if !s.pstate.c then s.setPC (base+524) else s.setPC next) := rfl
@[local simp] private theorem sc50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base (4*(50+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x11 - 0x10)) := rfl
@[local simp] private theorem sc51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base (4*(51+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x27 + r64 s .x9)) := rfl
@[local simp] private theorem sc52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base (4*(52+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x10 (r64 s .x9) 8) := rfl
@[local simp] private theorem sc53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base (4*(53+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x12 (r64 s .x9) 16) := rfl
@[local simp] private theorem sc54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base (4*(54+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (r64 s .x10 - r64 s .x12)) := rfl
@[local simp] private theorem sc55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base (4*(55+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x26) (r64 s .x11))).setPC next) := rfl
@[local simp] private theorem sc56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base (4*(56+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x26 (if !s.pstate.c then r64 s .x26 else r64 s .x11)) := rfl
@[local simp] private theorem sc57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base (4*(57+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x25 (r64 s .x23 &&& 0x1)) := rfl
@[local simp] private theorem sc58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base (4*(58+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x25 (r64 s .x25 + 0x1)) := rfl
@[local simp] private theorem sc59 (base : Word) (s : State) : scalar base s 59 = (
    s.setPC (base+308)) := rfl
@[local simp] private theorem sc77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base (4*(77+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (r64 s .x24 <<< (3 : Nat))) := rfl
@[local simp] private theorem sc78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base (4*(78+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (r64 s .x1 ||| r64 s .x25)) := rfl
@[local simp] private theorem sc79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base (4*(79+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x26)) := rfl
@[local simp] private theorem sc80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base (4*(80+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x21)) := rfl
@[local simp] private theorem sc81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base (4*(81+1))
    (s.setMem ((s.mem.write64 (address s.sp 128) (r64 s .x1)).write64 (address s.sp 136) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base (4*(82+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 192 .x0) := rfl
@[local simp] private theorem sc83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base (4*(83+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 0x80)) := rfl
@[local simp] private theorem sc84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base (4*(84+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x90)) := rfl
@[local simp] private theorem sc85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base (4*(85+1))
    (s.writeReg64 .lr next).setPC (base-1056)) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [57, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85]

theorem step_writeCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.writeCall h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : ¬c.room q < 17 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 17 := ok.2
  have headData := (headFacts valid queue).1
  have fits := (headFacts valid queue).2.2
  have lengthAt := md.length h xs queue
  have sentAt := md.sent h xs queue
  have load0 := changeAll.2.1 _ _ (e.stateRights _ fits.1.2).1
  have load1 := changeAll.2.1 _ _ (e.stateRights _ fits.2.2).1
  have notEnd := (headFacts valid queue).2.1
  have first : ∃ v, Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [44, 45, 46, 47, 48, 49]) v ∧ v.mem = t.mem ∧
      v.pc = b+200 ∧ v.sp = frame s ∧ v.status = .Running ∧ kept s v ∧
      registers s q v ⟨.loop,c⟩ ∧ v.readReg64 .x9 = h.heap.offset ∧ v.readReg64 .x11 = c.room q := by
    as_aux_lemma =>
      let v := roll b t ([44, 45, 46, 47, 48, 49] : List (Fin 142))
      have test : ∀ v : State, v = roll b t ([44, 45, 46, 47, 48, 49] : List (Fin 142)) →
        Located b t ([44, 45, 46, 47, 48, 49] : List (Fin 142)) ∧
        trace b t ([44, 45, 46, 47, 48, 49] : List (Fin 142)) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [44, 45, 46, 47, 48, 49] ∧
        v.mem = t.mem ∧ v.pc = b+200 ∧ v.sp = frame s ∧ v.status = .Running ∧ kept s v ∧
        registers s q v ⟨.loop,c⟩ ∧ v.readReg64 .x9 = h.heap.offset ∧ v.readReg64 .x11 = c.room q := by
        intro v hv
        simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
          Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
          answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,amount,BitVec.ofNat_toNat,BitVec.setWidth_eq] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt perm88 headEq difference roomNat headData notEnd
        simp (config := { implicitDefEqProofs := false }) [hv,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
          BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
          Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
          answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
          address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
          allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,amount,BitVec.ofNat_toNat,BitVec.setWidth_eq,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,
          conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,headAt,perm88,headEq,difference,roomNat,headData,notEnd,Nat.not_lt.mpr roomNat]
      obtain ⟨loc,tr,mem,result⟩ := test v rfl
      refine ⟨v,?_,mem,result⟩
      rw [← tr]
      exact loc.run
  obtain ⟨w,firstRun,mw,wp,ws,wl,⟨wa1,wa2,wa3,wa4,wa5⟩,⟨wc,wstr,wpos,wlimit,wflags,wwire,wstate,waddr,wfp,wext⟩,wh,wroom⟩ := first
  have middle : ∃ v, Segment b w (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [50, 51, 52, 53, 54, 55, 56]) v ∧ v.mem = t.mem ∧
      v.pc = b+228 ∧ v.sp = frame s ∧ v.status = .Running ∧ kept s v ∧
      registers s q v ⟨.loop,c⟩ ∧ v.readReg64 .x26 = amount q c h := by
    as_aux_lemma =>
      let v := roll b w ([50, 51, 52, 53, 54, 55, 56] : List (Fin 142))
      have test : ∀ v : State, v = roll b w ([50, 51, 52, 53, 54, 55, 56] : List (Fin 142)) →
        Located b w ([50, 51, 52, 53, 54, 55, 56] : List (Fin 142)) ∧
        trace b w ([50, 51, 52, 53, 54, 55, 56] : List (Fin 142)) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [50, 51, 52, 53, 54, 55, 56] ∧
        v.mem = t.mem ∧ v.pc = b+228 ∧ v.sp = frame s ∧ v.status = .Running ∧ kept s v ∧
        registers s q v ⟨.loop,c⟩ ∧ v.readReg64 .x26 = amount q c h := by
        intro v hv
        have pickData (a d : Word) : (if (VarintLength.ARM64.compareFlags a d).c = false then a else d) =
            if a < d then a else d := by
          rw [VarintLength.ARM64.compare_carry]
          simp [BitVec.lt_def]

        simp [word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
          Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
          answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq] at mw wp ws wl wa1 wa2 wa3 wa4 wa5 wc wstr wpos wlimit wflags wwire wstate waddr wfp wh wroom conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt perm88 headEq difference roomNat lengthAt sentAt load0 load1 headData notEnd
        simp (config := { implicitDefEqProofs := false }) [hv,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
          word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
          Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
          answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
          address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
          allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq,AllocSlot.ARM64.compare_z,pickData,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,
          mw,wp,ws,wl,wa1,wa2,wa3,wa4,wa5,wc,wstr,wpos,wlimit,wflags,wwire,wstate,waddr,wfp,wh,wroom,conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,headAt,perm88,headEq,difference,roomNat,lengthAt,sentAt,load0,load1,headData,notEnd]
        rw [amount,Cursor.room,show (16 : Word) = 16#64 from rfl]
      obtain ⟨loc,tr,mem,result⟩ := test v rfl
      refine ⟨v,?_,mem,result⟩
      rw [← tr]
      exact loc.run
  obtain ⟨v,lead,memV,pcV,spV,liveV,⟨a1,a2,a3,a4,a5⟩,⟨vconn,vstream,vpos,vlimit,vflags,vwire,vstate,vaddr,vfp,extV⟩,countV⟩ := middle
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 128 (by decide)).2
  have set128 := stored t.mem (frame s+word 128) (key q (dataHeader q c h))
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) := st.word (stackRest s q 128 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 136 (by decide)).2
  have skip136x128 := stackOther s (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (dataHeader q c h).length 128 136 (by decide) (by decide) (by decide)
  have set136 := stored (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) := stable0.word (stackRest s q 136 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 192 (by decide)).2
  have skip192x128 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) ((buffers s).pos q c) 128 192 (by decide) (by decide) (by decide)
  have skip192x136 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) ((buffers s).pos q c) 136 192 (by decide) (by decide) (by decide)
  have set192 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) (frame s+word 192) ((buffers s).pos q c)
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) (frame s+word 192) ((buffers s).pos q c)) := stable1.word (stackRest s q 192 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq] at memV pcV spV liveV a1 a2 a3 a4 a5 vconn vstream vpos vlimit vflags vwire vstate vaddr vfp countV conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt perm88 headEq difference roomNat lengthAt sentAt load0 load1 headData notEnd grant0 set128 grant1 skip136x128 set136 image1 grant2 skip192x128 skip192x136 set192 image2
  let y := roll b v (code q ⟨.writeCall h xs,c⟩)
  have check : ∀ y : State, y = roll b v (code q ⟨.writeCall h xs,c⟩) →
      Located b v (code q ⟨.writeCall h xs,c⟩) ∧
      trace b v (code q ⟨.writeCall h xs,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [57, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85] ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (dataHeader q c h))) (frame s+word 136) (dataHeader q c h).length) (frame s+word 192) ((buffers s).pos q c)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.writeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) y ∧ packed (instanceAt b s q ⟨.writeCall h xs,c⟩ (Job.header (writing q c h))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.header (writing q c h)) = .header r → Memory.read64 y.mem ((buffers s).args+64) = ((buffers s).pos q c)) := by
    as_aux_lemma =>
      intro y hy
      simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
        BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
        Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
        answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
        address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
        allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,BitVec.ofNat_toNat,BitVec.setWidth_eq,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,
        memV,pcV,spV,liveV,a1,a2,a3,a4,a5,vconn,vstream,vpos,vlimit,vflags,vwire,vstate,vaddr,vfp,countV,conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,headAt,perm88,headEq,difference,roomNat,lengthAt,sentAt,load0,load1,headData,notEnd,grant0,set128,grant1,skip136x128,set136,image1,grant2,skip192x128,skip192x136,set192,image2]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b v (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 [57, 58, 59, 77, 78, 79, 80, 81, 82, 83, 84, 85]) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable2
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.writeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((agree.localStore (privateOf (stackStore s 128 (by decide))) (key q (dataHeader q c h))).localStore (privateOf (stackStore s 136 (by decide))) (dataHeader q c h).length).localStore (privateOf (stackStore s 192 (by decide))) ((buffers s).pos q c))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (writing q c h))) rfl stableY keptY regsY argsY packY posY (by intro eq; cases eq) agreeY
  exact ⟨u,⟨y,firstRun.append (lead.append run),child⟩,next⟩

end Libp2p.MplexEmit.ARM64
