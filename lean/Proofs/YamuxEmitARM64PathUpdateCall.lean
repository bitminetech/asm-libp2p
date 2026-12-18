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

@[local simp] private theorem sc82 (base : Word) (s : State) : scalar base s 82 = (
    let next := address base (4*(82+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 80) := rfl
@[local simp] private theorem sc83 (base : Word) (s : State) : scalar base s 83 = (
    let next := address base (4*(83+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (65536))).setPC next) := rfl
@[local simp] private theorem sc84 (base : Word) (s : State) : scalar base s 84 = (
    let next := address base (4*(84+1))
    if !s.pstate.c then s.setPC (base+456) else s.setPC next) := rfl
@[local simp] private theorem sc85 (base : Word) (s : State) : scalar base s 85 = (
    let next := address base (4*(85+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x10 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc86 (base : Word) (s : State) : scalar base s 86 = (
    let next := address base (4*(86+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x10) (0xc))).setPC next) := rfl
@[local simp] private theorem sc87 (base : Word) (s : State) : scalar base s 87 = (
    let next := address base (4*(87+1))
    if !s.pstate.c then s.setPC (base+788) else s.setPC next) := rfl
@[local simp] private theorem sc88 (base : Word) (s : State) : scalar base s 88 = (
    let next := address base (4*(88+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x21)) := rfl
@[local simp] private theorem sc89 (base : Word) (s : State) : scalar base s 89 = (
    let next := address base (4*(89+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (0x1)) := rfl
@[local simp] private theorem sc90 (base : Word) (s : State) : scalar base s 90 = (
    let next := address base (4*(90+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (0x0)) := rfl
@[local simp] private theorem sc91 (base : Word) (s : State) : scalar base s 91 = (
    let next := address base (4*(91+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x24)) := rfl
@[local simp] private theorem sc92 (base : Word) (s : State) : scalar base s 92 = (
    let next := address base (4*(92+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (r64 s .x9)) := rfl
@[local simp] private theorem sc93 (base : Word) (s : State) : scalar base s 93 = (
    let next := address base (4*(93+1))
    (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc94 (base : Word) (s : State) : scalar base s 94 = (
    let next := address base (4*(94+1))
    (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next) := rfl
@[local simp] private theorem sc95 (base : Word) (s : State) : scalar base s 95 = (
    let next := address base (4*(95+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x0) := rfl
@[local simp] private theorem sc96 (base : Word) (s : State) : scalar base s 96 = (
    let next := address base (4*(96+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 0x60)) := rfl
@[local simp] private theorem sc97 (base : Word) (s : State) : scalar base s 97 = (
    let next := address base (4*(97+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x68)) := rfl
@[local simp] private theorem sc98 (base : Word) (s : State) : scalar base s 98 = (
    let next := address base (4*(98+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 0x70)) := rfl
@[local simp] private theorem sc99 (base : Word) (s : State) : scalar base s 99 = (
    let next := address base (4*(99+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (s.sp + 0x78)) := rfl
@[local simp] private theorem sc100 (base : Word) (s : State) : scalar base s 100 = (
    let next := address base (4*(100+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 0x80)) := rfl
@[local simp] private theorem sc101 (base : Word) (s : State) : scalar base s 101 = (
    let next := address base (4*(101+1))
    (s.writeReg64 .lr next).setPC (base-288)) := rfl

theorem step_updateCall (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.updateCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : ¬c.pending < 65536 ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have pendingAt := md.pending
  have perm80 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 80 (by decide) (by decide)).2).1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have pendNat : ¬c.pending.toNat < 65536 := ok.1
  have roomNat : ¬(c.room q).toNat < 12 := ok.2
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have set96 := stored t.mem (frame s+word 96) 1
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 96) 1) := st.word (stackRest s q 96 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have skip104x96 := stackOther s (Memory.write64 t.mem (frame s+word 96) 1) 0 96 104 (by decide) (by decide) (by decide)
  have set104 := stored (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) := stable0.word (stackRest s q 104 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 112 (by decide)).2
  have skip112x96 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) q.id 96 112 (by decide) (by decide) (by decide)
  have skip112x104 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) q.id 104 112 (by decide) (by decide) (by decide)
  have set112 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) := stable1.word (stackRest s q 112 (by decide) (by decide))
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 120 (by decide)).2
  have skip120x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) c.pending 96 120 (by decide) (by decide) (by decide)
  have skip120x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) c.pending 104 120 (by decide) (by decide) (by decide)
  have skip120x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) c.pending 112 120 (by decide) (by decide) (by decide)
  have set120 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) := stable2.word (stackRest s q 120 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant4 := ((allChanges stable3).2.2.1 _ 8).trans (e.stack 144 (by decide)).2
  have skip144x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) ((buffers s).pos q c) 96 144 (by decide) (by decide) (by decide)
  have skip144x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) ((buffers s).pos q c) 104 144 (by decide) (by decide) (by decide)
  have skip144x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) ((buffers s).pos q c) 112 144 (by decide) (by decide) (by decide)
  have skip144x120 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) ((buffers s).pos q c) 120 144 (by decide) (by decide) (by decide)
  have set144 := stored (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) (frame s+word 144) ((buffers s).pos q c)
  have stable4 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) (frame s+word 144) ((buffers s).pos q c)) := stable3.word (stackRest s q 144 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 pendingAt perm80 difference pendNat roomNat grant0 set96 grant1 skip104x96 set104 image1 grant2 skip112x96 skip112x104 set112 grant3 skip120x96 skip120x104 skip120x112 set120 image3 grant4 skip144x96 skip144x104 skip144x112 skip144x120 set144 image4
  let y := roll b t (code q ⟨.updateCall,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.updateCall,c⟩) →
      Located b t (code q ⟨.updateCall,c⟩) ∧
      trace b t (code q ⟨.updateCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateCall,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 0) (frame s+word 112) q.id) (frame s+word 120) c.pending) (frame s+word 144) ((buffers s).pos q c)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.updateCall,c⟩) ∧
      Args (instanceAt b s q ⟨.updateCall,c⟩ (Job.header (YamuxEmit.grant q c))) y ∧ packed (instanceAt b s q ⟨.updateCall,c⟩ (Job.header (YamuxEmit.grant q c))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.header (YamuxEmit.grant q c)) = .header r → Memory.read64 y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,pendingAt,perm80,difference,pendNat,roomNat,grant0,set96,grant1,skip104x96,set104,image1,grant2,skip112x96,skip112x104,set112,grant3,skip120x96,skip120x104,skip120x112,set120,image3,grant4,skip144x96,skip144x104,skip144x112,skip144x120,set144,image4]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateCall,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable4
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.updateCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 96 (by decide))) 1).localStore (privateOf (stackStore s 104 (by decide))) 0).localStore (privateOf (stackStore s 112 (by decide))) q.id).localStore (privateOf (stackStore s 120 (by decide))) c.pending).localStore (privateOf (stackStore s 144 (by decide))) ((buffers s).pos q c))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (YamuxEmit.grant q c))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.YamuxEmit.ARM64
