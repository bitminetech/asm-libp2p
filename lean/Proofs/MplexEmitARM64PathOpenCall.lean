import Proofs.MplexEmitARM64StartOpen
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

@[local simp] private theorem sc43 (base : Word) (s : State) : scalar base s 43 = (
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

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [43, 77, 78, 79, 80, 81, 82, 83, 84, 85]

private theorem keepDigit (s : State) (m : Memory) (v : Word) (k j : Nat)
    (range : k+8 ≤ 96 ∨ 116 ≤ k) (hi : k+8 ≤ 208) (hj : j < 20) :
    Memory.read8 (Memory.write64 m (frame s+word k) v) (frame s+96+word j) = Memory.read8 m (frame s+96+word j) := by
  have st : Stable (Contains (frame s+word k) 8) m (Memory.write64 m (frame s+word k) v) :=
    (Stable.refl _ _).word (fun _ h => h)
  apply st.read8
  rintro ⟨l,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at eq
  have := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat,show (96 : Word).toNat = 96 by rfl] at this
  omega

theorem step_openCall (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.openCall,c⟩ := by
  intro rs path ok t0 inv
  obtain ⟨v,first,start⟩ := startOpen e c ok inv
  obtain ⟨t,loop,⟨st,agree,digitsAt⟩,names⟩ := makeName e c _ start
  obtain ⟨pc,⟨sp,live,⟨k1,k2,k3,k4,k5⟩,conn,stream,limit,flags,wire,state,addr,fp⟩,pos,kind,len,val,ten,baseDigit⟩ := digitsAt
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have grant0 := (changeAll.2.2.1 _ 8).trans (e.stack 128 (by decide)).2
  have set128 := stored t.mem (frame s+word 128) (key q (openHeader q))
  have stable0 : Stable (rest s q) (spills s) (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) := st.word (stackRest s q 128 (by decide) (by decide))
  have grant1 := (changeAll.2.2.1 _ 8).trans (e.stack 136 (by decide)).2
  have skip136x128 := stackOther s (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (openHeader q).length 128 136 (by decide) (by decide) (by decide)
  have set136 := stored (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) := stable0.word (stackRest s q 136 (by decide) (by decide))
  have image1 := loaded e (allChanges stable1)
  have grant2 := ((allChanges stable1).2.2.1 _ 8).trans (e.stack 192 (by decide)).2
  have skip192x128 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) ((buffers s).pos q c) 128 192 (by decide) (by decide) (by decide)
  have skip192x136 := stackOther s (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) ((buffers s).pos q c) 136 192 (by decide) (by decide) (by decide)
  have set192 := stored (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) (frame s+word 192) ((buffers s).pos q c)
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) (frame s+word 192) ((buffers s).pos q c)) := stable1.word (stackRest s q 192 (by decide) (by decide))
  have image2 := loaded e (allChanges stable2)
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit] at sp live k1 k2 k3 k4 k5 conn stream limit flags wire state addr fp pc im pos kind len val ten baseDigit aligned running grant0 set128 grant1 skip136x128 set136 image1 grant2 skip192x128 skip192x136 set192 image2
  let y := roll b t (code q ⟨.openCall,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.openCall,c⟩) →
      Located b t (code q ⟨.openCall,c⟩) ∧
      trace b t (code q ⟨.openCall,c⟩) = block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 (code q ⟨.openCall,c⟩) ∧
      y.mem = (Memory.write64 (Memory.write64 (Memory.write64 t.mem (frame s+word 128) (key q (openHeader q))) (frame s+word 136) (openHeader q).length) (frame s+word 192) ((buffers s).pos q c)) ∧
      kept s y ∧ registers s q y (Edge.dst q ⟨.openCall,c⟩) ∧
      Args (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) y ∧ packed (instanceAt b s q ⟨.openCall,c⟩ (Job.header (opening q c))) (Memory.read64 y.mem) (buffers s).args ∧
      (∀ r, (Job.header (opening q c)) = .header r → Memory.read64 y.mem ((buffers s).args+64) = ((buffers s).pos q c)) := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,Invocation.first,Invocation.second,Invocation.third,Addresses.body,instanceAt,context,target,mplex_headerBase,chunk_takeBase,take,payload,reset,closing,opening,writing,key,dataHeader,resetHeader,closeHeader,openHeader,side,bit,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,Args,packed,removeBase,BitVec.ofNat_toNat,HeapFree.word,select,
      sp,live,k1,k2,k3,k4,k5,conn,stream,limit,flags,wire,state,addr,fp,pc,im,pos,kind,len,val,ten,baseDigit,aligned,running,grant0,set128,grant1,skip136x128,set136,image1,grant2,skip192x128,skip192x136,set192,image2]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (block b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c 0 0 (code q ⟨.openCall,c⟩)) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨keptY,regsY,argsY,packY,posY⟩ := ctrl
  have stableY : Stable (rest s q) (spills s) y.mem := by rw [mem]; exact stable2
  have agreeY : Agree (scratch s) (beforeCall s q rs ⟨.openCall,c⟩) y.mem := by
    rw [mem,modelCall]
    exact (((agree.localStore (privateOf (stackStore s 128 (by decide))) (key q (openHeader q))).localStore (privateOf (stackStore s 136 (by decide))) (openHeader q).length).localStore (privateOf (stackStore s 192 (by decide))) ((buffers s).pos q c))
  have namesY : named s q y := by
    intro j hj
    have bound : j < 20 := Nat.lt_of_lt_of_le hj (digitsBound q.id 20)
    rw [mem,keepDigit s _ _ 192 j (by decide) (by decide) bound,keepDigit s _ _ 136 j (by decide) (by decide) bound,keepDigit s _ _ 128 j (by decide) (by decide) bound]
    exact names j hj
  obtain ⟨u,child,next⟩ := continueCall e path ok (j:=(Job.header (opening q c))) rfl stableY keptY regsY argsY packY posY (fun _ => namesY) agreeY
  exact ⟨u,⟨y,(first.append loop).append run,child⟩,next⟩

end Libp2p.MplexEmit.ARM64
