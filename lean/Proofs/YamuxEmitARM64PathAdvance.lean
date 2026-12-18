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

@[local simp] private theorem sc152 (base : Word) (s : State) : scalar base s 152 = (
    let next := address base (4*(152+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x0 s.sp 144) := rfl
@[local simp] private theorem sc153 (base : Word) (s : State) : scalar base s 153 = (
    let next := address base (4*(153+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 s.sp 128) := rfl
@[local simp] private theorem sc154 (base : Word) (s : State) : scalar base s 154 = (
    let next := address base (4*(154+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x0) 0 .x9) := rfl
@[local simp] private theorem sc155 (base : Word) (s : State) : scalar base s 155 = (
    let next := address base (4*(155+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 ((s.mem.read32 (address s.sp 136)).setWidth 64)) := rfl
@[local simp] private theorem sc156 (base : Word) (s : State) : scalar base s 156 = (
    let next := address base (4*(156+1))
    (s.setMem (s.mem.write32 (address (r64 s .x0) 8) ((r64 s .x9).setWidth 32))).setPC next) := rfl
@[local simp] private theorem sc157 (base : Word) (s : State) : scalar base s 157 = (
    let next := address base (4*(157+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (r64 s .x0 + 0xc)) := rfl
@[local simp] private theorem sc158 (base : Word) (s : State) : scalar base s 158 = (
    let next := address base (4*(158+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x21 (r64 s .x0 + r64 s .x25)) := rfl
@[local simp] private theorem sc159 (base : Word) (s : State) : scalar base s 159 = (
    let next := address base (4*(159+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 64) := rfl
@[local simp] private theorem sc160 (base : Word) (s : State) : scalar base s 160 = (
    let next := address base (4*(160+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x9 - r64 s .x25)) := rfl
@[local simp] private theorem sc161 (base : Word) (s : State) : scalar base s 161 = (
    let next := address base (4*(161+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x20) 64 .x9) := rfl
@[local simp] private theorem sc162 (base : Word) (s : State) : scalar base s 162 = (
    s.setPC (base+456)) := rfl

theorem step_advance (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.advance h xs,c⟩ := by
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
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  have space : ¬ c.room q < 12 := by have h13 : ¬ c.room q < 13 := ok.2.2; bv_omega
  have enough := headerFits valid space
  obtain ⟨dest,bytes⟩ := ans
  have published := publishEq e enough (writing q c h).header t.mem bytes
  have stable := publishRest enough (writing q c h).header st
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
  have cr : Memory.read64 t.mem ((buffers s).stream q+64) = c.credit := by
    have d := readState e agree _ (streamField valid 64 (by decide) (by decide))
    have j := e.view.pending rs c h xs path
    simp only [model,word,Addresses.stream,buffers,BitVec.ofNat_add,BitVec.add_assoc] at d j ⊢
    exact d.trans j
  have fit64 := streamField valid 64 (by decide) (by decide)
  have priorState64 := priorState e enough (writing q c h).header t.mem _ fit64
  have stateR64 := (allChanges stable).2.1 _ _ (e.stateRights _ fit64.2).1
  have stateW64 := ((allChanges stable).2.2.1 _ 8).trans (e.stateRights _ fit64.2).2
  have stable64 := stable.word (v:=(c.credit-ChunkTake.count (take q c h))) (stateWord s q _ fit64)
  have endImage := loaded e (allChanges stable64)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat] at writeLow writeHigh
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,BitVec.ofNat_toNat] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 ext difference dest published nextImage midImage endImage writeLow writeHigh readTail read128 read144 cr ext priorState64 stateR64 stateW64
  let y := roll b t (code q ⟨.advance h xs,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.advance h xs,c⟩) →
      Located b t (code q ⟨.advance h xs,c⟩) ∧
      trace b t (code q ⟨.advance h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.advance h xs,c⟩ ∧
      y.mem = (Memory.write64 (publish s q c (writing q c h).header t.mem) ((buffers s).stream q+64) (c.credit-ChunkTake.count (take q c h))) ∧
      Control b s q (Edge.dst q ⟨.advance h xs,c⟩) y := by as_aux_lemma =>
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,BitVec.ofNat_toNat,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,ext,difference,dest,published,nextImage,midImage,endImage,writeLow,writeHigh,readTail,read128,read144,cr,ext,priorState64,stateR64,stateW64]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.advance h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]
    simpa [word,Addresses.stream,Addresses.connection,buffers,BitVec.ofNat_add,BitVec.add_assoc] using stable64
  · rw [mem,modelMove s q _ _ ok rfl]
    simpa [edits,word] using ((publishAgree (g:=c) s q (writing q c h).header agree).word ((buffers s).stream q+64) (c.credit-ChunkTake.count (take q c h)))

end Libp2p.YamuxEmit.ARM64
