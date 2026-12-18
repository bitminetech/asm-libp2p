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

@[local simp] private theorem sc18 (base : Word) (s : State) : scalar base s 18 = (
    let next := address base (4*(18+1))
    (s.setPState (logic (r64 s .x23 &&& 0x20))).setPC next) := rfl
@[local simp] private theorem sc19 (base : Word) (s : State) : scalar base s 19 = (
    let next := address base (4*(19+1))
    if s.pstate.z then s.setPC (base+184) else s.setPC next) := rfl
@[local simp] private theorem sc20 (base : Word) (s : State) : scalar base s 20 = (
    let next := address base (4*(20+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc21 (base : Word) (s : State) : scalar base s 21 = (
    let next := address base (4*(21+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0xc))).setPC next) := rfl
@[local simp] private theorem sc22 (base : Word) (s : State) : scalar base s 22 = (
    let next := address base (4*(22+1))
    if !s.pstate.c then s.setPC (base+788) else s.setPC next) := rfl
@[local simp] private theorem sc23 (base : Word) (s : State) : scalar base s 23 = (
    let next := address base (4*(23+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x21)) := rfl
@[local simp] private theorem sc24 (base : Word) (s : State) : scalar base s 24 = (
    let next := address base (4*(24+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (0x1)) := rfl
@[local simp] private theorem sc25 (base : Word) (s : State) : scalar base s 25 = (
    let next := address base (4*(25+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (0x8)) := rfl
@[local simp] private theorem sc26 (base : Word) (s : State) : scalar base s 26 = (
    let next := address base (4*(26+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x24)) := rfl
@[local simp] private theorem sc27 (base : Word) (s : State) : scalar base s 27 = (
    let next := address base (4*(27+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (0x0)) := rfl
@[local simp] private theorem sc28 (base : Word) (s : State) : scalar base s 28 = (
    let next := address base (4*(28+1))
    (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc29 (base : Word) (s : State) : scalar base s 29 = (
    let next := address base (4*(29+1))
    (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next) := rfl
@[local simp] private theorem sc30 (base : Word) (s : State) : scalar base s 30 = (
    let next := address base (4*(30+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x0) := rfl
@[local simp] private theorem sc31 (base : Word) (s : State) : scalar base s 31 = (
    let next := address base (4*(31+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 0x60)) := rfl
@[local simp] private theorem sc32 (base : Word) (s : State) : scalar base s 32 = (
    let next := address base (4*(32+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x68)) := rfl
@[local simp] private theorem sc33 (base : Word) (s : State) : scalar base s 33 = (
    let next := address base (4*(33+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 0x70)) := rfl
@[local simp] private theorem sc34 (base : Word) (s : State) : scalar base s 34 = (
    let next := address base (4*(34+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (s.sp + 0x78)) := rfl
@[local simp] private theorem sc35 (base : Word) (s : State) : scalar base s 35 = (
    let next := address base (4*(35+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 0x80)) := rfl
@[local simp] private theorem sc36 (base : Word) (s : State) : scalar base s 36 = (
    let next := address base (4*(36+1))
    (s.writeReg64 .lr next).setPC (base-288)) := rfl

theorem step_resetCall (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.resetCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : bit c.flags 32 ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 12 := ok.2
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have set96 := stored t.mem (frame s+word 96) 1
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 96) 1) := st.word (stackRest s q 96 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have skip104x96 := stackOther s (Memory.write64 t.mem (frame s+word 96) 1) 8 96 104 (by decide) (by decide) (by decide)
  have set104 := stored (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) := stable0.word (stackRest s q 104 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 112 (by decide)).2
  have skip112x96 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) q.id 96 112 (by decide) (by decide) (by decide)
  have skip112x104 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) q.id 104 112 (by decide) (by decide) (by decide)
  have set112 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) := stable1.word (stackRest s q 112 (by decide) (by decide))
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 120 (by decide)).2
  have skip120x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) 0 96 120 (by decide) (by decide) (by decide)
  have skip120x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) 0 104 120 (by decide) (by decide) (by decide)
  have skip120x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) 0 112 120 (by decide) (by decide) (by decide)
  have set120 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) := stable2.word (stackRest s q 120 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant4 := ((allChanges stable3).2.2.1 _ 8).trans (e.stack 144 (by decide)).2
  have skip144x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 96 144 (by decide) (by decide) (by decide)
  have skip144x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 104 144 (by decide) (by decide) (by decide)
  have skip144x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 112 144 (by decide) (by decide) (by decide)
  have skip144x120 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 120 144 (by decide) (by decide) (by decide)
  have set144 := stored (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)
  have stable4 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)) := stable3.word (stackRest s q 144 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 difference roomNat grant0 set96 grant1 skip104x96 set104 image1 grant2 skip112x96 skip112x104 set112 grant3 skip120x96 skip120x104 skip120x112 set120 image3 grant4 skip144x96 skip144x104 skip144x112 skip144x120 set144 image4
  let y := roll b t (code q ⟨.resetCall,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.resetCall,c⟩) →
      Located b t (code q ⟨.resetCall,c⟩) ∧
      trace b t (code q ⟨.resetCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.resetCall,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) 8) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.resetCall,c⟩) ∧
      Args (instanceAt b s q ⟨.resetCall,c⟩ (Job.header (Record.reset (c.pos q)))) y ∧ packed (instanceAt b s q ⟨.resetCall,c⟩ (Job.header (Record.reset (c.pos q)))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.header (Record.reset (c.pos q))) = .header r → Memory.read64 y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,difference,roomNat,grant0,set96,grant1,skip104x96,set104,image1,grant2,skip112x96,skip112x104,set112,grant3,skip120x96,skip120x104,skip120x112,set120,image3,grant4,skip144x96,skip144x104,skip144x112,skip144x120,set144,image4]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.resetCall,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable4
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.resetCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 96 (by decide))) 1).localStore (privateOf (stackStore s 104 (by decide))) 8).localStore (privateOf (stackStore s 112 (by decide))) q.id).localStore (privateOf (stackStore s 120 (by decide))) 0).localStore (privateOf (stackStore s 144 (by decide))) ((buffers s).pos q c))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (Record.reset (c.pos q)))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.YamuxEmit.ARM64
