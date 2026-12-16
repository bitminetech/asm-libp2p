import Proofs.ScoreDeliveryARM64Memory
namespace Libp2p.ScoreDelivery.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


def AtMesh (b : Word) (s t : State) (q : Request) :=
  t.mem = firstMem s q ∧ t.pc = b+116 ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ptr t = cell (ptr s) q ∧ t.readReg64 .x6 = topicSlot (ptr s) q ∧
  t.readVReg64 2 = 0x3ff0000000000000 ∧ t.fpsr = firstFlags s q ∧ Kept s t

theorem toMesh (e : CallBoundary b s q) (h : Ready b s t q) :
    ∃ u, Segment b t (firstTrace b s q) u ∧ AtMesh b s u q := by
  obtain ⟨mem,pc,run,sp,ptr0,r6,r2,fp,amb,regs⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,counter,cap,_⟩ := e.fields
  have g0 := e.firstCounter
  have g1 := e.firstLimit
  have g2 := e.firstWrite
  have init := keep amb regs
  simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc] at ptr0 r6 r2 counter cap g0 g1 g2
  by_cases z : q.first = 0#64
  · let path : List (Fin 38) := [22,23]
    have all : Located b t path ∧ trace b t path = firstTrace b s q ∧
        AtMesh b s (roll b t path) q := by
      unfold AtMesh
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,init.chain ?_⟩
      all_goals simp [firstTrace,firstMem,firstStep,firstFlags,Kept,retained,ambient,
      path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,addOne,applyCap,State.readVReg64,State.readVReg128,
      State.writeVReg64,State.writeVReg128,State.orFpsr,VRegFile.read,VRegFile.write,
      BitVec.setWidth_setWidth_of_le,BehaviourPenalty.ARM64.addOneEq,capEq,capped,raiseBits,accrue,
      ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc,mem,pc,run,sp,ptr0,r6,r2,fp,g0,g1,g2,counter,cap,e.code,z]
      all_goals try intro i n0 n1 n2; simp [n0,n1,n2]
      all_goals erw [BehaviourPenalty.ARM64.addOneEq q.firstCount] <;> rfl
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩
  · let path : List (Fin 38) := [22,23,24,25,26,27,28]
    have all : Located b t path ∧ trace b t path = firstTrace b s q ∧
        AtMesh b s (roll b t path) q := by
      unfold AtMesh
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,init.chain ?_⟩
      all_goals simp [firstTrace,firstMem,firstStep,firstFlags,Kept,retained,ambient,
      path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,addOne,applyCap,State.readVReg64,State.readVReg128,
      State.writeVReg64,State.writeVReg128,State.orFpsr,VRegFile.read,VRegFile.write,
      BitVec.setWidth_setWidth_of_le,BehaviourPenalty.ARM64.addOneEq,capEq,capped,raiseBits,accrue,
      ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc,mem,pc,run,sp,ptr0,r6,r2,fp,g0,g1,g2,counter,cap,e.code,z]
      all_goals try intro i n0 n1 n2; simp [n0,n1,n2]
      all_goals erw [BehaviourPenalty.ARM64.addOneEq q.firstCount] <;> rfl
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreDelivery.ARM64
