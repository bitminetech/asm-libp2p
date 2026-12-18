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

@[local simp] private theorem sc44 (base : Word) (s : State) : scalar base s 44 = (
    let next := address base (4*(44+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    load .x9 (r64 s .x20) 88) := rfl
@[local simp] private theorem sc45 (base : Word) (s : State) : scalar base s 45 = (
    let next := address base (4*(45+1))
    (s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next) := rfl
@[local simp] private theorem sc46 (base : Word) (s : State) : scalar base s 46 = (
    let next := address base (4*(46+1))
    if s.pstate.z then s.setPC (base+240) else s.setPC next) := rfl
@[local simp] private theorem sc47 (base : Word) (s : State) : scalar base s 47 = (
    let next := address base (4*(47+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    write .x11 (r64 s .x22 - r64 s .x21)) := rfl
@[local simp] private theorem sc48 (base : Word) (s : State) : scalar base s 48 = (
    let next := address base (4*(48+1))
    (s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0x11))).setPC next) := rfl
@[local simp] private theorem sc49 (base : Word) (s : State) : scalar base s 49 = (
    let next := address base (4*(49+1))
    if !s.pstate.c then s.setPC (base+524) else s.setPC next) := rfl

private def code (_q : Request) (_e : Edge) : List (Fin 142) := [44, 45, 46, 47, 48, 49]

theorem step_dataFull (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.dataFull h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : c.room q < 17 := ok.2
  try simp [needsClose,bit] at testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  simp [BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at conn stream pos limit flags wire state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running testOk headAt perm88 headEq difference
  let y := roll b t (code q ⟨.dataFull h xs,c⟩)
  have check : ∀ y : State, y = roll b t (code q ⟨.dataFull h xs,c⟩) →
      Located b t (code q ⟨.dataFull h xs,c⟩) ∧
      trace b t (code q ⟨.dataFull h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩ ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.dataFull h xs,c⟩) y := by
    intro y hy
    simp (config := { implicitDefEqProofs := false }) [hy,code,event,block,traceAt,trace,Located,roll,Control,registers,kept,logic,
      BitVec.lt_def,BitVec.le_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,current,opened,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,testOk,headAt,perm88,headEq,difference]
  obtain ⟨loc,tr,mem,ctrl⟩ := check y rfl
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.MplexEmit.ARM64
