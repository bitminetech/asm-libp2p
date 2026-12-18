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

@[local simp] private theorem sc114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base (4*(114+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x20)) := rfl
@[local simp] private theorem sc115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base (4*(115+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (r64 s .x21)) := rfl
@[local simp] private theorem sc116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base (4*(116+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x26)) := rfl
@[local simp] private theorem sc117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base (4*(117+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x3 (r64 s .x0) 88) := rfl
@[local simp] private theorem sc118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base (4*(118+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x0 - r64 s .x27)) := rfl
@[local simp] private theorem sc119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base (4*(119+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (r64 s .x1 &&& 0x7)) := rfl
@[local simp] private theorem sc120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base (4*(120+1))
    (s.setMem ((s.mem.write64 (address s.sp 128) (r64 s .x3)).write64 (address s.sp 136) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base (4*(121+1))
    (s.setMem ((s.mem.write64 (address s.sp 144) (r64 s .x0)).write64 (address s.sp 152) (r64 s .x4))).setPC next) := rfl
@[local simp] private theorem sc122 (base : Word) (s : State) : scalar base s 122 = (
    let next := address base (4*(122+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x1 &&& 0xfffffffffffffff8)) := rfl
@[local simp] private theorem sc123 (base : Word) (s : State) : scalar base s 123 = (
    let next := address base (4*(123+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x27)) := rfl
@[local simp] private theorem sc124 (base : Word) (s : State) : scalar base s 124 = (
    let next := address base (4*(124+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x80)) := rfl
@[local simp] private theorem sc125 (base : Word) (s : State) : scalar base s 125 = (
    let next := address base (4*(125+1))
    (s.writeReg64 .lr next).setPC (base-1008)) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125]

theorem step_takeCall (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.takeCall h xs,c⟩ := by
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
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 17 := ok.2
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head.trans (headFacts valid queue).1
  have perm88 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have shiftEq := bodyShift (pos:=c.pos q) (size:=Header.size q (dataHeader q c h)) e.outputAlign
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 128 (by decide)).2
  have set128 := stored t.mem (frame s+word 128) h.heap.offset
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 128) h.heap.offset) := st.word (stackRest s q 128 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 136 (by decide)).2
  have skip136x128 := stackOther s (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (amount q c h) 128 136 (by decide) (by decide) (by decide)
  have set136 := stored (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) := stable0.word (stackRest s q 136 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 144 (by decide)).2
  have skip144x128 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (word q.slot) 128 144 (by decide) (by decide) (by decide)
  have skip144x136 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (word q.slot) 136 144 (by decide) (by decide) (by decide)
  have set144 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) := stable1.word (stackRest s q 144 (by decide) (by decide))
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 152 (by decide)).2
  have skip152x128 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (word (take q c h).shift) 128 152 (by decide) (by decide) (by decide)
  have skip152x136 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (word (take q c h).shift) 136 152 (by decide) (by decide) (by decide)
  have skip152x144 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (word (take q c h).shift) 144 152 (by decide) (by decide) (by decide)
  have set152 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (frame s+word 152) (word (take q c h).shift)
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (frame s+word 152) (word (take q c h).shift)) := stable2.word (stackRest s q 152 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk difference roomNat headAt perm88 shiftEq ext grant0 set128 grant1 skip136x128 set136 image1 grant2 skip144x128 skip144x136 set144 grant3 skip152x128 skip152x136 skip152x144 set152 image3
  let y := roll b t (code q ⟨.takeCall h xs,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.takeCall h xs,c⟩) →
      Located b t (code q ⟨.takeCall h xs,c⟩) ∧
      trace b t (code q ⟨.takeCall h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.takeCall h xs,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) h.heap.offset) (frame s+word 136) (amount q c h)) (frame s+word 144) (word q.slot)) (frame s+word 152) (word (take q c h).shift)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.takeCall h xs,c⟩) ∧
      Args (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (payload q c h) (take q c h))) y ∧ packed (instanceAt b s q ⟨.takeCall h xs,c⟩ (Job.consume (payload q c h) (take q c h))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.consume (payload q c h) (take q c h)) = .header r → Memory.read64 y.mem ((buffers s).args+64) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,difference,roomNat,headAt,perm88,shiftEq,ext,grant0,set128,grant1,skip136x128,set136,image1,grant2,skip144x128,skip144x136,set144,grant3,skip152x128,skip152x136,skip152x144,set152,image3]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.takeCall h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable3
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.takeCall h xs,c⟩) y.mem := by
    rw [mem,modelCall]
    exact ((((agree.localStore (privateOf (stackStore s 128 (by decide))) h.heap.offset).localStore (privateOf (stackStore s 136 (by decide))) (amount q c h)).localStore (privateOf (stackStore s 144 (by decide))) (word q.slot)).localStore (privateOf (stackStore s 152 (by decide))) (word (take q c h).shift))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.consume (payload q c h) (take q c h))) rfl stableY keptY regsY argsY packY posY (by intro eq; cases eq) agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.MplexEmit.ARM64
