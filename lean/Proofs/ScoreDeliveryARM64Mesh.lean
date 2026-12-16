import Proofs.ScoreDeliveryARM64First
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


def Done (s t : State) (q : Request) :=
  t.pc = s.readReg64 .lr ∧ t.status = .Running ∧ t.sp = s.sp ∧ ptr t = 0 ∧
  t.mem = result s q ∧ t.fpsr = flags .arm64 raiseBits q s.fpsr ∧ Kept s t

theorem mesh (e : CallBoundary b s q) (act : active q) (h : AtMesh b s t q) :
    ∃ u, Segment b t (meshTrace b s q) u ∧ Done s u q := by
  obtain ⟨mem,pc,run,sp,ptr0,r6,two,fp,k⟩ := h
  obtain ⟨member,counter,cap⟩ := meshFields e
  have st := firstOwned s act
  have im := loaded e st
  have g := st.2.1 _ _ e.member
  have g0 := st.2.1 _ _ e.meshCounter
  have g1 := st.2.1 _ _ e.meshLimit
  have g2 := (st.2.2.1 _ _).trans e.meshWrite
  have finalImage := loaded e (preserved s q)
  have link := k.link
  have me : (inMesh q) ↔ q.membership.getLsbD 1 = true := flag1 _
  have first : firstMem s q = firstStep .arm64 Memory.write64 (ptr s) q s.mem := rfl
  have endMem : result s q = meshStep .arm64 Memory.write64 (ptr s) q (firstMem s q) := by
    rw [result,reference,if_pos act]; rfl
  have endFp : flags .arm64 raiseBits q s.fpsr =
      if inMesh q then accrue .arm64 raiseBits (firstFlags s q) q.meshCount q.meshCap else firstFlags s q := by
    rw [flags,if_pos act]; rfl
  simp [ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc,State.readVReg64,State.readVReg128,VRegFile.read] at ptr0 r6 two member counter cap g g0 g1 g2 link
  by_cases onMesh : inMesh q
  · have bit : q.membership.getLsbD 1 = true := me.mp onMesh
    change q.membership[1] = true at bit
    let path : List (Fin 38) := [29,30,31,32,33,34,35,36,37]
    simp [endMem,meshStep,onMesh,capped,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc] at finalImage
    have all : Located b t path ∧ trace b t path = meshTrace b s q ∧ Done s (roll b t path) q := by
      unfold Done
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,k.chain ?_⟩
      all_goals simp [meshTrace,endMem,meshStep,endFp,Kept,retained,ambient,
      path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,addOne,applyCap,State.readVReg64,State.readVReg128,
      State.writeVReg64,State.writeVReg128,State.orFpsr,VRegFile.read,VRegFile.write,
      BitVec.setWidth_setWidth_of_le,BehaviourPenalty.ARM64.addOneEq,capEq,capped,raiseBits,accrue,
      ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc,mem,pc,run,sp,ptr0,r6,two,fp,g,g0,g1,g2,counter,cap,member,im,bit,onMesh,link,
        finalImage,BitVec.sub_eq_add_neg]
      all_goals try erw [BehaviourPenalty.ARM64.addOneEq q.meshCount] <;> try rfl
      all_goals try exact finalImage
      all_goals try apply And.intro
      all_goals try intro i hi; simp [keepReg i hi 0#5 (by decide),keepReg i hi 3#5 (by decide)]
      all_goals try intro i n0 n1 n2; simp [n0,n1,n2]
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩
  · have bit : q.membership.getLsbD 1 = false := Bool.eq_false_iff.mpr (fun x => onMesh (me.mpr x))
    change q.membership[1] = false at bit
    let path : List (Fin 38) := [29,30,11,12]
    simp [endMem,meshStep,onMesh,capped,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc] at finalImage
    have all : Located b t path ∧ trace b t path = meshTrace b s q ∧ Done s (roll b t path) q := by
      unfold Done
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,k.chain ?_⟩
      all_goals simp [meshTrace,endMem,meshStep,endFp,Kept,retained,ambient,
      path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,addOne,applyCap,State.readVReg64,State.readVReg128,
      State.writeVReg64,State.writeVReg128,State.orFpsr,VRegFile.read,VRegFile.write,
      BitVec.setWidth_setWidth_of_le,BehaviourPenalty.ARM64.addOneEq,capEq,capped,raiseBits,accrue,
      ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x6,Reg.lr,word,BitVec.add_assoc,mem,pc,run,sp,ptr0,r6,two,fp,g,g0,g1,g2,counter,cap,member,im,bit,onMesh,link,
        finalImage,BitVec.sub_eq_add_neg]
      all_goals try erw [BehaviourPenalty.ARM64.addOneEq q.meshCount] <;> try rfl
      all_goals try exact finalImage
      all_goals try apply And.intro
      all_goals try intro i hi; simp [keepReg i hi 0#5 (by decide),keepReg i hi 3#5 (by decide)]
      all_goals try intro i n0 n1 n2; simp [n0,n1,n2]
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreDelivery.ARM64
