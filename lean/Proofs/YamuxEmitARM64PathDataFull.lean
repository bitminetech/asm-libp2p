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

theorem step_dataFull (e : Boundary b s q initial) (c : Cursor) (h : Chunk) (xs : List Chunk) :
    Progress b s q initial ⟨.dataFull h xs,c⟩ := by
  intro rs path ok t inv
  obtain ⟨st,agree,control⟩ := inv
  obtain ⟨pc,sp,live,⟨k1,k2,k3,k4,k5⟩,⟨conn,stream,pos,limit,flags,wire,start,state,addr,fp,ext⟩,ans⟩ := control
  have changeAll := allChanges st
  have im := loaded e changeAll
  have aligned := spAlignedOf t (by rw [sp]; have := e.stackAlignment; unfold frame; bv_omega)
  rw [State.spAligned,sp] at aligned
  have running := e.running
  have queue : c.queue = h::xs := ok.1
  have testOk : c.credit ≠ 0 ∧ c.room q < 13 := ok.2
  try simp [needsClose,bit] at testOk
  obtain ⟨ok1,ok2⟩ := testOk
  have valid : Ready q c := e.valid _ _ path
  have md : Metadata (Memory.read64 t.mem) (buffers s) q c := fields e path True.intro agree
  have headAt := md.head
  have perm88 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 88 (by decide) (by decide)).2).1
  have creditAt := md.credit
  have perm64 := changeAll.2.1 _ _ (e.stateRights _ (streamField valid 64 (by decide) (by decide)).2).1
  have headEq : c.head ≠ -1 := (headFacts valid queue).1.symm ▸ (headFacts valid queue).2.1
  have difference : dst s+q.skip+q.capacity - (dst s+c.pos q) = c.room q := by unfold Cursor.pos Cursor.room; bv_omega
  simp [BitVec.lt_def,word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient] at conn stream pos limit flags wire start state addr fp pc sp live k1 k2 k3 k4 k5 im aligned running ok1 ok2 headAt perm88 creditAt perm64 headEq difference
  have sc114 (base : Word) (s : State) : scalar base s 114 = (
    let next := address base (4*(114+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
load .x9 (r64 s .x20) 88) := rfl
  have sc115 (base : Word) (s : State) : scalar base s 115 = (
    let next := address base (4*(115+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
(s.setPState ((AddWithCarry64 (r64 s .x9) 0x1 false).2)).setPC next) := rfl
  have sc116 (base : Word) (s : State) : scalar base s 116 = (
    let next := address base (4*(116+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
if s.pstate.z then s.setPC (base+652) else s.setPC next) := rfl
  have sc117 (base : Word) (s : State) : scalar base s 117 = (
    let next := address base (4*(117+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
load .x10 (r64 s .x20) 64) := rfl
  have sc118 (base : Word) (s : State) : scalar base s 118 = (
    let next := address base (4*(118+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
if r64 s .x10 = 0 then s.setPC (base+788) else s.setPC next) := rfl
  have sc119 (base : Word) (s : State) : scalar base s 119 = (
    let next := address base (4*(119+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
write .x11 (r64 s .x22 - r64 s .x21)) := rfl
  have sc120 (base : Word) (s : State) : scalar base s 120 = (
    let next := address base (4*(120+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
(s.setPState (VarintLength.ARM64.compareFlags (r64 s .x11) (0xd))).setPC next) := rfl
  have sc121 (base : Word) (s : State) : scalar base s 121 = (
    let next := address base (4*(121+1))
    let write := fun r w => (s.writeReg64 r w).setPC next
    let load := fun r b o => write r (s.mem.read64 (address b o))
    let store := fun b o r => (s.setMem (s.mem.write64 (address b o) (r64 s r))).setPC next
    let f := s.sp - 160
    let pair := (s.mem.write64 f (r64 s (.gpr 29))).write64 (f+8) (r64 s .lr)
if !s.pstate.c then s.setPC (base+788) else s.setPC next) := rfl
  let y := roll b t (code q ⟨.dataFull h xs,c⟩)
  have test : Located b t (code q ⟨.dataFull h xs,c⟩) ∧
      trace b t (code q ⟨.dataFull h xs,c⟩) = traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩ ∧
      y.mem = t.mem ∧
      Control b s q (Edge.dst q ⟨.dataFull h xs,c⟩) y := by
    simp [y,code,event,traceAt,trace,Located,roll,Control,registers,kept,logic,
      word,ptr,dst,receipt,arg,buffers,Addresses.stream,Addresses.pos,Addresses.connection,location,
      Edge.src,Edge.dst,resume,BitVec.ofNat_add,BitVec.add_assoc,BitVec.sub_eq_add_neg,
      answer,opened,granted,resetCursor,finCursor,afterWrite,Cursor.pos,Cursor.room,State.readReg64,RegFile.read,Reg.x29,Reg.lr,State.spAligned,ambient,
      sc114,sc115,sc116,sc117,sc118,sc119,sc120,sc121,address,r64,State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      allowed,instructions,accesses,PeerRelease.ARM64.accesses,evalAddrMode,MemWidth.bytes,State.readVReg128,AllocSlot.ARM64.compare_z,VarintLength.ARM64.compare_carry,emptyHead,
      conn,stream,pos,limit,flags,wire,start,state,addr,fp,pc,sp,live,k1,k2,k3,k4,k5,im,aligned,running,ok1,ok2,headAt,perm88,creditAt,perm64,headEq,difference]
  obtain ⟨loc,tr,mem,ctrl⟩ := test
  have run : Segment b t (traceAt b (ptr s) (frame s) (arg s) (dst s) (receipt s) q ⟨.dataFull h xs,c⟩) y := by
    rw [← tr]
    exact loc.run
  refine ⟨y,⟨y,run,rfl⟩,?_,?_,ctrl⟩
  · rw [mem]; exact st
  · rw [mem,modelMove s q _ _ ok rfl]; exact agree

end Libp2p.YamuxEmit.ARM64
