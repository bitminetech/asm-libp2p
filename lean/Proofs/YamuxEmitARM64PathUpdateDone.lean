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

@[local simp] private theorem sc102 (base : Word) (s : State) : scalar base s 102 = (
    let next := address base (4*(102+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 144) := rfl
@[local simp] private theorem sc103 (base : Word) (s : State) : scalar base s 103 = (
    let next := address base (4*(103+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 s.sp 128) := rfl
@[local simp] private theorem sc104 (base : Word) (s : State) : scalar base s 104 = (
    let next := address base (4*(104+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x0) 0 .x9) := rfl
@[local simp] private theorem sc105 (base : Word) (s : State) : scalar base s 105 = (
    let next := address base (4*(105+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)) := rfl
@[local simp] private theorem sc106 (base : Word) (s : State) : scalar base s 106 = (
    let next := address base (4*(106+1))
    (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next) := rfl
@[local simp] private theorem sc107 (base : Word) (s : State) : scalar base s 107 = (
    let next := address base (4*(107+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x0 + 0xc)) := rfl
@[local simp] private theorem sc108 (base : Word) (s : State) : scalar base s 108 = (
    let next := address base (4*(108+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 (r64 s .x0)) := rfl
@[local simp] private theorem sc109 (base : Word) (s : State) : scalar base s 109 = (
    let next := address base (4*(109+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 80) := rfl
@[local simp] private theorem sc110 (base : Word) (s : State) : scalar base s 110 = (
    let next := address base (4*(110+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x10 (r64 s .x20) 72) := rfl
@[local simp] private theorem sc111 (base : Word) (s : State) : scalar base s 111 = (
    let next := address base (4*(111+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x10 (r64 s .x10 + r64 s .x9)) := rfl
@[local simp] private theorem sc112 (base : Word) (s : State) : scalar base s 112 = (
    let next := address base (4*(112+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x20) 72 .x10) := rfl
@[local simp] private theorem sc113 (base : Word) (s : State) : scalar base s 113 = (
    let next := address base (4*(113+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x20) 80 .xzr) := rfl

theorem step_updateDone (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.updateDone,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have testOk : ¬c.room q < 12 := ok
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have space : ¬ c.room q < 12 := ok
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (YamuxEmit.grant q c).header t.mem bytes
  have stable := publishRest enough (YamuxEmit.grant q c).header st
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
  have fit72 := streamField valid 72 (by decide) (by decide)
  have priorState72 := priorState e enough (YamuxEmit.grant q c).header t.mem _ fit72
  have old72 := md.receive
  have stateR72 := (allChanges stable).2.1 _ _ (e.stateRights _ fit72.2).1
  have stateW72 := ((allChanges stable).2.2.1 _ 8).trans (e.stateRights _ fit72.2).2
  have stable72 := stable.word (v:=(c.receive+c.pending)) (stateWord s q _ fit72)
  have image72 := loaded e (allChanges stable72)
  have fit80 := streamField valid 80 (by decide) (by decide)
  have priorState80 := priorState e enough (YamuxEmit.grant q c).header t.mem _ fit80
  have old80 := md.pending
  have stateR80 := (allChanges stable).2.1 _ _ (e.stateRights _ fit80.2).1
  have stateW80 := ((allChanges stable72).2.2.1 _ 8).trans (e.stateRights _ fit80.2).2
  have stable80 := stable72.word (v:=0) (stateWord s q _ fit80)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,BitVec.ofNat_toNat] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk difference dest published nextImage midImage writeLow writeHigh readTail read128 read144 priorState72 old72 stateR72 stateW72 image72 priorState80 old80 stateR80 stateW80
  let y := roll b t (code q ⟨.updateDone,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.updateDone,c⟩) →
      Located b t (code q ⟨.updateDone,c⟩) ∧
      trace b t (code q ⟨.updateDone,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateDone,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 (publish s q c (YamuxEmit.grant q c).header t.mem) ((buffers s).stream q+72) (c.receive+c.pending)) ((buffers s).stream q+80) 0) ∧
      Control b s q (Edge.dst q ⟨.updateDone,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,BitVec.ofNat_toNat,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,difference,dest,published,nextImage,midImage,writeLow,writeHigh,readTail,read128,read144,priorState72,old72,stateR72,stateW72,image72,priorState80,old80,stateR80,stateW80]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.updateDone,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable80
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [edits,word] using (((publishAgree (g:=c) s q (YamuxEmit.grant q c).header agree).word ((buffers s).stream q+72) (c.receive+c.pending)).word ((buffers s).stream q+80) 0)

end Libp2p.YamuxEmit.ARM64
