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

private theorem choose (f : Word) (ok : bit f 6) :
    (if f &&& 4 = 0 then (f &&& 2) >>> (1 : Nat) else 2) = (if bit f 4 then 2 else 1) := by
  unfold bit at *
  by_cases h : f &&& 4 = 0
  · rw [if_pos h,if_neg (fun ne => ne h)]
    have low (x : Word) (m : 7 &&& x = x) : f &&& x = (f &&& 7) &&& x := by
      rw [BitVec.and_assoc,m]
    rw [low 6 (by decide)] at ok
    rw [low 4 (by decide)] at h
    rw [low 2 (by decide)]
    have bound : (f &&& 7).toNat < 8 := by
      rw [BitVec.toNat_and]
      change f.toNat &&& (2^3-1) < 8
      rw [Nat.and_two_pow_sub_one_eq_mod]
      omega
    generalize f &&& 7 = a at *
    revert h ok
    have casesLow : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
      simp only [← BitVec.toNat_inj]
      change a.toNat = 0 ∨ a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 3 ∨ a.toNat = 4 ∨ a.toNat = 5 ∨ a.toNat = 6 ∨ a.toNat = 7
      omega
    rcases casesLow with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  · rw [if_neg h,if_pos h]

@[local simp] private theorem sc46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base (4*(46+1))
    (s.setPState (logic (r64 s .x23 &&& 0x6))).setPC next) := rfl
@[local simp] private theorem sc47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base (4*(47+1))
    if s.pstate.z then s.setPC (base+328) else s.setPC next) := rfl
@[local simp] private theorem sc48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base (4*(48+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base (4*(49+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x9) (0xc))).setPC next) := rfl
@[local simp] private theorem sc50 (base : Word) (s : State) : scalar base s 50 = (
    let next := address base (4*(50+1))
    if !s.pstate.c then s.setPC (base+788) else s.setPC next) := rfl
@[local simp] private theorem sc51 (base : Word) (s : State) : scalar base s 51 = (
    let next := address base (4*(51+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x23 &&& 0x2)) := rfl
@[local simp] private theorem sc52 (base : Word) (s : State) : scalar base s 52 = (
    let next := address base (4*(52+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (r64 s .x2 >>> (1 : Nat))) := rfl
@[local simp] private theorem sc53 (base : Word) (s : State) : scalar base s 53 = (
    let next := address base (4*(53+1))
    (s.setPState (logic (r64 s .x23 &&& 0x4))).setPC next) := rfl
@[local simp] private theorem sc54 (base : Word) (s : State) : scalar base s 54 = (
    let next := address base (4*(54+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (0x2)) := rfl
@[local simp] private theorem sc55 (base : Word) (s : State) : scalar base s 55 = (
    let next := address base (4*(55+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (if !s.pstate.z then r64 s .x9 else r64 s .x2)) := rfl
@[local simp] private theorem sc56 (base : Word) (s : State) : scalar base s 56 = (
    let next := address base (4*(56+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x21)) := rfl
@[local simp] private theorem sc57 (base : Word) (s : State) : scalar base s 57 = (
    let next := address base (4*(57+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (0x1)) := rfl
@[local simp] private theorem sc58 (base : Word) (s : State) : scalar base s 58 = (
    let next := address base (4*(58+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (r64 s .x24)) := rfl
@[local simp] private theorem sc59 (base : Word) (s : State) : scalar base s 59 = (
    let next := address base (4*(59+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (0x0)) := rfl
@[local simp] private theorem sc60 (base : Word) (s : State) : scalar base s 60 = (
    let next := address base (4*(60+1))
    (s.setMem ((s.mem.write64 (address s.sp 96) (r64 s .x1)).write64 (address s.sp 104) (r64 s .x2))).setPC next) := rfl
@[local simp] private theorem sc61 (base : Word) (s : State) : scalar base s 61 = (
    let next := address base (4*(61+1))
    (s.setMem ((s.mem.write64 (address s.sp 112) (r64 s .x3)).write64 (address s.sp 120) (r64 s .x4))).setPC next) := rfl
@[local simp] private theorem sc62 (base : Word) (s : State) : scalar base s 62 = (
    let next := address base (4*(62+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store s.sp 144 .x0) := rfl
@[local simp] private theorem sc63 (base : Word) (s : State) : scalar base s 63 = (
    let next := address base (4*(63+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (s.sp + 0x60)) := rfl
@[local simp] private theorem sc64 (base : Word) (s : State) : scalar base s 64 = (
    let next := address base (4*(64+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x1 (s.sp + 0x68)) := rfl
@[local simp] private theorem sc65 (base : Word) (s : State) : scalar base s 65 = (
    let next := address base (4*(65+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x2 (s.sp + 0x70)) := rfl
@[local simp] private theorem sc66 (base : Word) (s : State) : scalar base s 66 = (
    let next := address base (4*(66+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x3 (s.sp + 0x78)) := rfl
@[local simp] private theorem sc67 (base : Word) (s : State) : scalar base s 67 = (
    let next := address base (4*(67+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x4 (s.sp + 0x80)) := rfl
@[local simp] private theorem sc68 (base : Word) (s : State) : scalar base s 68 = (
    let next := address base (4*(68+1))
    (s.writeReg64 .lr next).setPC (base-288)) := rfl

theorem step_openCall (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.openCall,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : bit c.flags 6 ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have roomNat : ¬(c.room q).toNat < 12 := ok.2
  have chosen := choose c.flags ok.1
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 96 (by decide)).2
  have set96 := stored t.mem (frame s+word 96) 1
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 96) 1) := st.word (stackRest s q 96 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 104 (by decide)).2
  have skip104x96 := stackOther s (Memory.write64 t.mem (frame s+word 96) 1) (if bit c.flags 4 then 2 else 1) 96 104 (by decide) (by decide) (by decide)
  have set104 := stored (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) := stable0.word (stackRest s q 104 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 112 (by decide)).2
  have skip112x96 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) q.id 96 112 (by decide) (by decide) (by decide)
  have skip112x104 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) q.id 104 112 (by decide) (by decide) (by decide)
  have set112 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) := stable1.word (stackRest s q 112 (by decide) (by decide))
  have grant3 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 120 (by decide)).2
  have skip120x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) 0 96 120 (by decide) (by decide) (by decide)
  have skip120x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) 0 104 120 (by decide) (by decide) (by decide)
  have skip120x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) 0 112 120 (by decide) (by decide) (by decide)
  have set120 := stored (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0
  have stable3 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) := stable2.word (stackRest s q 120 (by decide) (by decide))
  have image3 := loaded e (allChanges stable3)
  have grant4 := ((allChanges stable3).2.2.1 _ 8).trans (e.stack 144 (by decide)).2
  have skip144x96 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 96 144 (by decide) (by decide) (by decide)
  have skip144x104 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 104 144 (by decide) (by decide) (by decide)
  have skip144x112 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 112 144 (by decide) (by decide) (by decide)
  have skip144x120 := stackOther s (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) ((buffers s).pos q c) 120 144 (by decide) (by decide) (by decide)
  have set144 := stored (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)
  have stable4 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)) := stable3.word (stackRest s q 144 (by decide) (by decide))
  have image4 := loaded e (allChanges stable4)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 difference roomNat chosen grant0 set96 grant1 skip104x96 set104 image1 grant2 skip112x96 skip112x104 set112 grant3 skip120x96 skip120x104 skip120x112 set120 image3 grant4 skip144x96 skip144x104 skip144x112 skip144x120 set144 image4
  let y := roll b t (code q ⟨.openCall,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.openCall,c⟩) →
      Located b t (code q ⟨.openCall,c⟩) ∧
      trace b t (code q ⟨.openCall,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.openCall,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 96) 1) (frame s+word 104) (if bit c.flags 4 then 2 else 1)) (frame s+word 112) q.id) (frame s+word 120) 0) (frame s+word 144) ((buffers s).pos q c)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.openCall,c⟩) ∧
      Args (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) y ∧ packed (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.header (opening q c)) = .header r → Memory.read64 y.mem ((buffers s).args+48) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,yamux_headerBase,chunk_takeBase,take,Record.header,opening,YamuxEmit.grant,writing,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,difference,roomNat,chosen,grant0,set96,grant1,skip104x96,set104,image1,grant2,skip112x96,skip112x104,set112,grant3,skip120x96,skip120x104,skip120x112,set120,image3,grant4,skip144x96,skip144x104,skip144x112,skip144x120,set144,image4]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.openCall,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable4
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.openCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((((agree.localStore (privateOf (stackStore s 96 (by decide))) 1).localStore (privateOf (stackStore s 104 (by decide))) (if bit c.flags 4 then 2 else 1)).localStore (privateOf (stackStore s 112 (by decide))) q.id).localStore (privateOf (stackStore s 120 (by decide))) 0).localStore (privateOf (stackStore s 144 (by decide))) ((buffers s).pos q c))
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (opening q c))) rfl stableY keptY regsY argsY packY posY agreeY
  exact ⟨u,⟨y,run,child⟩,next⟩

end Libp2p.YamuxEmit.ARM64
