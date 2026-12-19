import Proofs.PeerDownARM64Clean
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


theorem disabled (e : Boundary c s) (h : At c s t (c.base+152))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer)
    (old : Original c.a (peek t.mem)) (off : c.a.q.departure.scoring = 0) :
    ∃ u, Segment c.base t (disabledEvents c) u ∧ At c s u (c.base+208) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.readReg64 .x2 = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g38_0 := h.stable.2.1 (c.a.state+920) 8 (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g39_0 := h.stable.2.1 (c.a.state+984) 8 (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img state req peer sc rt off g38_0 g39_0 aligned
  let path : List (Fin 61) := [38, 39, 40]
  have run : Located c.base t path ∧ trace c.base t path = disabledEvents c := by
    simp [path,trace,Located,roll,disabledEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,off,g38_0,g39_0,aligned]
  let u := roll c.base t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,disabledEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,off,g38_0,g39_0,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,disabledEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,off,g38_0,g39_0,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,disabledEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,off,g38_0,g39_0,aligned]

theorem expired (e : Boundary c s) (h : At c s t (c.base+152))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer)
    (old : Original c.a (peek t.mem)) (on : c.a.q.departure.scoring ≠ 0) (off : c.a.q.retention = 0) :
    ∃ u, Segment c.base t (expiredEvents c) u ∧ At c s u (c.base+208) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ ptr u = c.a.state ∧ arg u = c.a.request ∧ u.readReg64 .x2 = c.a.peer := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g38_0 := h.stable.2.1 (c.a.state+920) 8 (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g39_0 := h.stable.2.1 (c.a.state+984) 8 (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img state req peer sc rt on off g38_0 g39_0 aligned
  let path : List (Fin 61) := [38, 39, 40, 41]
  have run : Located c.base t path ∧ trace c.base t path = expiredEvents c := by
    simp [path,trace,Located,roll,expiredEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,off,g38_0,g39_0,aligned]
  let u := roll c.base t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,expiredEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,off,g38_0,g39_0,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,expiredEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,off,g38_0,g39_0,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,expiredEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,off,g38_0,g39_0,aligned]

theorem preserve (e : Boundary c s) (h : At c s t (c.base+152))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer)
    (old : Original c.a (peek t.mem)) (on : c.a.q.departure.scoring ≠ 0) (keep : c.a.q.retention ≠ 0) :
    ∃ u, Segment c.base t (preserveEvents c) u ∧ At c s u (c.base+168) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ arg u = c.a.request ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .x4 = c.a.q.retention := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g38_0 := h.stable.2.1 (c.a.state+920) 8 (e.reads (c.a.state+920) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have g39_0 := h.stable.2.1 (c.a.state+984) 8 (e.reads (c.a.state+984) (.inr (.inl (.inr (.inr (.inr (.inl rfl)))))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have sc := old.scoring
  have rt := old.retention
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img state req peer sc rt on keep g38_0 g39_0 aligned
  let path : List (Fin 61) := [38, 39, 40, 41]
  have run : Located c.base t path ∧ trace c.base t path = preserveEvents c := by
    simp [path,trace,Located,roll,preserveEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g38_0,g39_0,aligned]
  let u := roll c.base t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,preserveEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g38_0,g39_0,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,preserveEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g38_0,g39_0,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,preserveEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,sc,rt,on,keep,g38_0,g39_0,aligned]

end Libp2p.PeerDown.ARM64
