import Proofs.PeerDownClose
import Proofs.PeerDownARM64Emit
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000


theorem unlink (e : Boundary c s) (h : At c s t (c.base+132)) (slots : Slots c s t.mem) :
    ∃ u, Segment c.base t (unlinkEvents c) u ∧ At c s u (c.base+152) ∧
      u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)) ∧ u.fpsr = t.fpsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.readReg64 .x2 = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g33_0 := h.stable.2.1 (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have g33_1 := h.stable.2.1 (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have g34_0 := h.stable.2.1 (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have g36_0 := (h.stable.2.2.1 (c.a.peer+8) 8).trans (e.writes (c.a.peer+8) (.inr (.inl (.inr (.inl rfl)))))
  have d36_0 := storeStable (x:=c.a.peer+8) e h.stable (.inr (.inl (.inr (.inl rfl)))) (BitVec.allOnes 64)
  have img36 := loaded e d36_0
  have g37_0 := (d36_0.2.2.1 (c.a.peer+80) 8).trans (e.writes (c.a.peer+80) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have d37_0 := storeStable (x:=c.a.peer+80) e d36_0 (.inr (.inl (.inr (.inr (.inl rfl))))) (BitVec.allOnes 64)
  have g37_1 := (d36_0.2.2.1 (c.a.peer+88) 8).trans (e.writes (c.a.peer+88) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have d37_1 := storeStable (x:=c.a.peer+88) e d37_0 (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))) (BitVec.allOnes 64)
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have state := slots.state
  have req := slots.request
  have peer := slots.peer
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img state req peer g33_0 g33_1 g34_0 g36_0 img36 g37_0 g37_1 aligned
  let path : List (Fin 61) := [33, 34, 35, 36, 37]
  have run : Located c.base t path ∧ trace c.base t path = unlinkEvents c := by
    simp [path,trace,Located,roll,unlinkEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,g33_0,g33_1,g34_0,g36_0,img36,g37_0,g37_1,aligned,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
  let u := roll c.base t path
  have memory : u.mem = (poke (poke (poke t.mem (c.a.peer+8) (BitVec.allOnes 64)) (c.a.peer+80) (BitVec.allOnes 64)) (c.a.peer+88) (BitVec.allOnes 64)) := by
    simp [u,path,trace,Located,roll,unlinkEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,g33_0,g33_1,g34_0,g36_0,img36,g37_0,g37_1,aligned,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d37_1
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,unlinkEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,g33_0,g33_1,g34_0,g36_0,img36,g37_0,g37_1,aligned,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,unlinkEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,g33_0,g33_1,g34_0,g36_0,img36,g37_0,g37_1,aligned,show BitVec.allOnes 64 = 18446744073709551615#64 by decide]

end Libp2p.PeerDown.ARM64
