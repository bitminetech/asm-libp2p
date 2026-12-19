import Proofs.GossipPeerDownARM64Flow
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


variable {cell topic count : Word} {row : Row}
theorem callMesh (e : Boundary c s)
    (h : At c s t (c.base+84))
    (slots : Slots c s t.mem cell topic count)
    (cellAt : ptr t = cell) (topicAt : arg t = topic) :
    ∃ u, Segment c.base t (prepareLeave c) u ∧ At c s u (c.base+7904) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧
      ptr u = cell ∧ arg u = topic ∧ u.readReg64 .x2 = c.a.time ∧ u.readReg64 .x3 = c.a.scoring ∧
      u.readReg64 .lr = c.base+96 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have time := slots.time
  have cfg := slots.cfg
  have g21_0 := h.stable.2.1 (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inl rfl)))))
  have g22_0 := h.stable.2.1 (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inl rfl))))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img time cfg cellAt topicAt aligned g21_0 g22_0
  let path : List (Fin 53) := [21, 22, 23]
  have run : Located c.base t path ∧ trace c.base t path = prepareLeave c := by
    simp [path,trace,Located,roll,prepareLeave,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,time,cfg,cellAt,topicAt,aligned,g21_0,g22_0]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,prepareLeave,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,time,cfg,cellAt,topicAt,aligned,g21_0,g22_0]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,prepareLeave,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,time,cfg,cellAt,topicAt,aligned,g21_0,g22_0]
  · simp [u,path,trace,Located,roll,prepareLeave,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,time,cfg,cellAt,topicAt,aligned,g21_0,g22_0]

end Libp2p.GossipPeerDown.ARM64
