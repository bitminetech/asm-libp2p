import Proofs.YamuxEmitARM64Header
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

@[local simp] private theorem sc69 (base : Word) (s : State) : scalar base s 69 = (
    let next := address base (4*(69+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 144) := rfl
@[local simp] private theorem sc70 (base : Word) (s : State) : scalar base s 70 = (
    let next := address base (4*(70+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 s.sp 128) := rfl
@[local simp] private theorem sc71 (base : Word) (s : State) : scalar base s 71 = (
    let next := address base (4*(71+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x0) 0 .x9) := rfl
@[local simp] private theorem sc72 (base : Word) (s : State) : scalar base s 72 = (
    let next := address base (4*(72+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)) := rfl
@[local simp] private theorem sc73 (base : Word) (s : State) : scalar base s 73 = (
    let next := address base (4*(73+1))
    (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next) := rfl
@[local simp] private theorem sc74 (base : Word) (s : State) : scalar base s 74 = (
    let next := address base (4*(74+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x0 + 0xc)) := rfl
@[local simp] private theorem sc75 (base : Word) (s : State) : scalar base s 75 = (
    let next := address base (4*(75+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 (r64 s .x0)) := rfl
@[local simp] private theorem sc76 (base : Word) (s : State) : scalar base s 76 = (
    let next := address base (4*(76+1))
    (s.setPState (logic (r64 s .x23 &&& 0x4))).setPC next) := rfl
@[local simp] private theorem sc77 (base : Word) (s : State) : scalar base s 77 = (
    let next := address base (4*(77+1))
    if s.pstate.z then s.setPC (base+324) else s.setPC next) := rfl
@[local simp] private theorem sc78 (base : Word) (s : State) : scalar base s 78 = (
    let next := address base (4*(78+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x19) 1536) := rfl
@[local simp] private theorem sc79 (base : Word) (s : State) : scalar base s 79 = (
    let next := address base (4*(79+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x9 - 0x1)) := rfl
@[local simp] private theorem sc80 (base : Word) (s : State) : scalar base s 80 = (
    let next := address base (4*(80+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x19) 1536 .x9) := rfl
@[local simp] private theorem sc81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base (4*(81+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x23 (r64 s .x23 &&& 0xfffffffffffffff9)) := rfl

theorem step_ack (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.ack,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : bit c.flags 4 ∧ ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have space : ¬ c.room q < 12 := ok.2
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (opening q c).header t.mem bytes
  have stable := publishRest enough (opening q c).header st
  have nextImage := loaded e (allChanges stable)
  have low := e.outputWrite (c.pos q).toNat 8 (by omega)
  have high := e.outputWrite ((c.pos q).toNat+8) 4 (by omega)
  have part := firstWrite s enough t.mem (Memory.read64 t.mem ((buffers s).args+32))
  have middle : Stable (rest s q) (spills s) (Memory.write64 t.mem ((buffers s).pos q c) (Memory.read64 t.mem ((buffers s).args+32))) := by
    exact thenWrite st (widen part (fun _ x => .inr (.inr (.inr (.inr x)))))
  have midImage := loaded e (allChanges middle)
  have writeLow := (changeAll.2.2.1 _ 8).trans low
  have writeHigh := ((allChanges middle).2.2.1 _ 4).trans high
  have readTail := (allChanges middle).2.1 _ _ e.headerRead
  have read128 := changeAll.2.1 _ _ (e.stack 128 (by decide)).1
  have read144 := changeAll.2.1 _ _ (e.stack 144 (by decide)).1
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have fit1536 := backlogField valid
  have priorState1536 := priorState e enough (opening q c).header t.mem _ fit1536
  have old1536 := md.backlog
  have stateR1536 := (allChanges stable).2.1 _ _ (e.stateRights _ fit1536.2).1
  have stateW1536 := ((allChanges stable).2.2.1 _ 8).trans (e.stateRights _ fit1536.2).2
  have stable1536 := stable.word (v:=(c.backlog-1)) (stateWord s q _ fit1536)
  have image1536 := loaded e (allChanges stable1536)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,BitVec.ofNat_toNat] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 difference dest published nextImage midImage writeLow writeHigh readTail read128 read144 priorState1536 old1536 stateR1536 stateW1536 image1536
  let a0 := roll b t ([69,70,71,72,73] : List (Fin 208))
  have check : ∀ y : State, y = roll b t ([69,70,71,72,73] : List (Fin 208)) →
      Located b t ([69,70,71,72,73] : List (Fin 208)) ∧
      trace b t ([69,70,71,72,73] : List (Fin 208)) = (([69,70,71,72,73] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      y.mem = (publish s q c (opening q c).header t.mem) ∧
      y.pc = b+296 ∧ y.sp = frame s ∧ y.status = .Running ∧ kept s y ∧
      registers s q y (Edge.src ⟨.ack,c⟩) ∧ y.readReg64 .x0 = (buffers s).pos q c := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,BitVec.ofNat_toNat,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,difference,dest,published,nextImage,midImage,writeLow,writeHigh,readTail,read128,read144,priorState1536,old1536,stateR1536,stateW1536,image1536]
  obtain ⟨loc,tr,eq0,d0⟩ := check a0 rfl
  have lead : Segment b t ((([69,70,71,72,73] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c))) a0 := by
    rw [← tr]
    exact loc.run
  have mid : ∃ v, Segment b t (([69,70,71,72,73] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) v ∧
      v.mem = (publish s q c (opening q c).header t.mem) ∧
      v.pc = b+296 ∧ v.sp = frame s ∧ v.status = .Running ∧ kept s v ∧
      registers s q v (Edge.src ⟨.ack,c⟩) ∧ v.readReg64 .x0 = (buffers s).pos q c := ⟨a0,lead,eq0,d0⟩
  obtain ⟨v,first,memV,pcV,spV,liveV,⟨k1V,k2V,k3V,k4V,k5V⟩,⟨connV,streamV,posV,limitV,flagsV,wireV,startV,stateV,addrV,fpV,exV⟩,outV⟩ := mid
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at memV pcV spV liveV k1V k2V k3V k4V k5V outV connV streamV posV limitV flagsV wireV startV stateV addrV fpV
  rw [← memV] at nextImage priorState1536 stateR1536 stateW1536 image1536
  let y := roll b v ([74,75,76,77,78,79,80,81] : List (Fin 208))
  have check : ∀ y : State, y = roll b v ([74,75,76,77,78,79,80,81] : List (Fin 208)) →
      Located b v ([74,75,76,77,78,79,80,81] : List (Fin 208)) ∧
      trace b v ([74,75,76,77,78,79,80,81] : List (Fin 208)) = (([74,75,76,77,78,79,80,81] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c)) ∧
      y.mem = (Memory.write64 v.mem ((buffers s).connection q+1536) (c.backlog-1)) ∧
      Control b s q (Edge.dst q ⟨.ack,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,BitVec.ofNat_toNat,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      pcV,spV,liveV,k1V,k2V,k3V,k4V,k5V,outV,connV,streamV,posV,limitV,flagsV,wireV,startV,stateV,addrV,fpV,nextImage,priorState1536,stateR1536,stateW1536,image1536,old1536,aligned,running,ok1]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b v ((([74,75,76,77,78,79,80,81] : List (Fin 208)).map (event b (ptr s) (frame s) (arg s) (dst s) (receipt s) q c))) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,first.append run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem,memV]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable1536
  · rw [mem,memV,modelMove s q _ _ ok rfl]
    simpa [edits,word] using ((publishAgree (g:=c) s q (opening q c).header agree).word ((buffers s).connection q+1536) (c.backlog-1))

end Libp2p.YamuxEmit.ARM64
