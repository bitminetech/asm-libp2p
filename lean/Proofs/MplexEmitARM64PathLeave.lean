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

@[local simp] private theorem sc131 (base : Word) (s : State) : scalar base s 131 = (
    let next := address base (4*(131+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x20) 24 .x23) := rfl
@[local simp] private theorem sc132 (base : Word) (s : State) : scalar base s 132 = (
    let next := address base (4*(132+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x9 (r64 s .x21 - r64 s .x19)) := rfl
@[local simp] private theorem sc133 (base : Word) (s : State) : scalar base s 133 = (
    let next := address base (4*(133+1))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    store (r64 s .x28) 0 .x9) := rfl
@[local simp] private theorem sc134 (base : Word) (s : State) : scalar base s 134 = (
    let next := address base (4*(134+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x0 (0x0)) := rfl
@[local simp] private theorem sc135 (base : Word) (s : State) : scalar base s 135 = (
    let next := address base (4*(135+1))
    ((s.writeReg64 .x27 (s.mem.read64 (address s.sp 80))).writeReg64 .x28 (s.mem.read64 (address s.sp 88))).setPC next) := rfl
@[local simp] private theorem sc136 (base : Word) (s : State) : scalar base s 136 = (
    let next := address base (4*(136+1))
    ((s.writeReg64 .x25 (s.mem.read64 (address s.sp 64))).writeReg64 .x26 (s.mem.read64 (address s.sp 72))).setPC next) := rfl
@[local simp] private theorem sc137 (base : Word) (s : State) : scalar base s 137 = (
    let next := address base (4*(137+1))
    ((s.writeReg64 .x23 (s.mem.read64 (address s.sp 48))).writeReg64 .x24 (s.mem.read64 (address s.sp 56))).setPC next) := rfl
@[local simp] private theorem sc138 (base : Word) (s : State) : scalar base s 138 = (
    let next := address base (4*(138+1))
    ((s.writeReg64 .x21 (s.mem.read64 (address s.sp 32))).writeReg64 .x22 (s.mem.read64 (address s.sp 40))).setPC next) := rfl
@[local simp] private theorem sc139 (base : Word) (s : State) : scalar base s 139 = (
    let next := address base (4*(139+1))
    ((s.writeReg64 .x19 (s.mem.read64 (address s.sp 16))).writeReg64 .x20 (s.mem.read64 (address s.sp 24))).setPC next) := rfl
@[local simp] private theorem sc140 (base : Word) (s : State) : scalar base s 140 = (
    let next := address base (4*(140+1))
    let restored := (s.writeReg64 .sp (address s.sp 208)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)
    (restored.writeReg64 .lr (s.mem.read64 (address s.sp 8))).setPC next) := rfl
@[local simp] private theorem sc141 (base : Word) (s : State) : scalar base s 141 = (
    s.setPC (r64 s .lr)) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141]

theorem step_leave (e : Boundary b s q initial) (c : Cursor) :
    Progress b s q initial ⟨.leave,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have valid : Ready q c := e.valid _ _ path
  have countEq : dst s+(q.skip+c.used) - (dst s+q.skip) = c.used := by bv_omega
  have flagWrite := (changeAll.2.2.1 _ 8).trans (e.stateRights _ (streamField valid 24 (by decide) (by decide)).2).2
  have stable1 : Stable (rest s q) (spills s) (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) := st.word (stateWord s q _ (streamField valid 24 (by decide) (by decide)))
  have im1 := loaded e (allChanges stable1)
  have outputWrite := ((allChanges stable1).2.2.1 _ 8).trans e.receiptWrite
  have stable2 : Stable (rest s q) (spills s) (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) (receipt s) c.used) := stable1.word (fun _ g => Or.inr (Or.inr (Or.inr (.inl g))))
  have im2 := loaded e (allChanges stable2)
  have align := spAlignedOf s e.stackAlignment
  have read0 := (allChanges stable2).2.1 _ _ (e.stack 0 (by decide)).1
  have read8 := (allChanges stable2).2.1 _ _ (e.stack 8 (by decide)).1
  have read16 := (allChanges stable2).2.1 _ _ (e.stack 16 (by decide)).1
  have read24 := (allChanges stable2).2.1 _ _ (e.stack 24 (by decide)).1
  have read32 := (allChanges stable2).2.1 _ _ (e.stack 32 (by decide)).1
  have read40 := (allChanges stable2).2.1 _ _ (e.stack 40 (by decide)).1
  have read48 := (allChanges stable2).2.1 _ _ (e.stack 48 (by decide)).1
  have read56 := (allChanges stable2).2.1 _ _ (e.stack 56 (by decide)).1
  have read64 := (allChanges stable2).2.1 _ _ (e.stack 64 (by decide)).1
  have read72 := (allChanges stable2).2.1 _ _ (e.stack 72 (by decide)).1
  have read80 := (allChanges stable2).2.1 _ _ (e.stack 80 (by decide)).1
  have read88 := (allChanges stable2).2.1 _ _ (e.stack 88 (by decide)).1
  obtain ⟨save0,save8,save16,save24,save32,save40,save48,save56,save64,save72,save80,save88⟩ := restored e stable2
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,frame] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running countEq flagWrite im1 outputWrite im2 align read0 read8 read16 read24 read32 read40 read48 read56 read64 read72 read80 read88 save0 save8 save16 save24 save32 save40 save48 save56 save64 save72 save80 save88
  let y := roll b t (code q ⟨.leave,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.leave,c⟩) →
      Located b t (code q ⟨.leave,c⟩) ∧
      trace b t (code q ⟨.leave,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.leave,c⟩ ∧
      y.mem = (Memory.write64 (Memory.write64 t.mem (ptr s+word (q.slot+24)) c.flags) (receipt s) c.used) ∧
      y.readReg64 .x0 = 0 ∧ ChunkTake.ARM64.Preserved s y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,frame,BitVec.sub_add_cancel,ChunkTake.ARM64.Preserved,
      conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,countEq,flagWrite,im1,outputWrite,im2,align,read0,read8,read16,read24,read32,read40,read48,read56,read64,read72,read80,read88,save0,save8,save16,save24,save32,save40,save48,save56,save64,save72,save80,save88]
    intro j hj
    have idx : j = 16#5 ∨ j = 17#5 ∨ j = 18#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨ j = 31#5 := by bv_omega
    rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [k2,k3,k4,k5]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.leave,c⟩) y := by
    rw [← tr]
    exact loc.run
  obtain ⟨status,preserved⟩ := ctrl
  refine ⟨y,⟨y,run,rfl⟩,⟨status,preserved,foot (by rw [mem]; exact stable2)⟩,?_⟩
  rw [mem,modelMove s q _ _ ok rfl]
  simpa only [edits,writer,buffers,Addresses.stream,word,BitVec.ofNat_add,BitVec.add_assoc] using
    ((agree.word (ptr s+word (q.slot+24)) c.flags).word (receipt s) c.used)

end Libp2p.MplexEmit.ARM64
