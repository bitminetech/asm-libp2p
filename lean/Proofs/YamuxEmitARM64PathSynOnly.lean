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
@[local simp] private theorem sc81 (base : Word) (s : State) : scalar base s 81 = (
    let next := address base (4*(81+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x23 (r64 s .x23 &&& 0xfffffffffffffff9)) := rfl

theorem step_synOnly (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.synOnly,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : ¬bit c.flags 4 ∧ ¬c.room q < 12 := ok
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
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,BitVec.ofNat_toNat] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 difference dest published nextImage midImage writeLow writeHigh readTail read128 read144
  let y := roll b t (code q ⟨.synOnly,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.synOnly,c⟩) →
      Located b t (code q ⟨.synOnly,c⟩) ∧
      trace b t (code q ⟨.synOnly,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.synOnly,c⟩ ∧
      y.mem = (publish s q c (opening q c).header t.mem) ∧
      Control b s q (Edge.dst q ⟨.synOnly,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,BitVec.ofNat_toNat,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,difference,dest,published,nextImage,midImage,writeLow,writeHigh,readTail,read128,read144]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.synOnly,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [edits,word] using (publishAgree (g:=c) s q (opening q c).header agree)

end Libp2p.YamuxEmit.ARM64
