import Proofs.GossipPeerDownARM64Called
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
set_option maxHeartbeats 1500000


variable {cell topic count : Word} {row : Row}

theorem move (h : Held c s t) (live : u.status = .Running)
    (mem : Stable c.owned s.mem u.mem)
    (state : ScoreMeshLeave.ARM64.retained u = ScoreMeshLeave.ARM64.retained t)
    (regs : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      u.readReg64 (.gpr i) = t.readReg64 (.gpr i))
    (vec : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → u.readVReg128 i = t.readVReg128 i) :
    Held c s u :=
  ⟨live,mem,state.trans h.state,
    fun j hj a b => (regs j hj a b).trans (h.regs j hj a b),
    fun j a b => (vec j a b).trans (h.vectors j a b)⟩

theorem removeSubscriber (e : Boundary c s)
    (h : At c s t (c.base+100))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (memAt : peek t.mem cell = member row)
    (peersAt : peek t.mem (topic+312) = row.peers) :
    ∃ u, Segment c.base t (subscriptions c cell topic) u ∧ At c s u (c.base+120) ∧
      u.mem = poke t.mem (topic+312) (peers row) ∧ u.fpsr = t.fpsr ∧ ptr u = cell ∧ arg u = topic ∧ u.readReg64 .x4 = member row ∧ u.readReg64 .x6 = peers row := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have stable := storeStable (x:=topic+312) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) (peers row)
  have g25_0 := h.stable.2.1 (cell) 8 (e.reads (cell) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g27_0 := h.stable.2.1 (topic+312) 8 (e.reads (topic+312) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g29_0 := (h.stable.2.2.1 (topic+312) 8).trans (e.writes (topic+312) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt memAt peersAt aligned g25_0 g27_0 g29_0
  let path : List (Fin 53) := [25, 26, 27, 28, 29]
  have run : Located c.base t path ∧ trace c.base t path = subscriptions c cell topic := by
    simp [path,trace,Located,roll,subscriptions,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,aligned,g25_0,g27_0,g29_0,peers,fanout]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke t.mem (topic+312) (peers row) := by
        simp [u,path,trace,Located,roll,subscriptions,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,aligned,g25_0,g27_0,g29_0,peers,fanout]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,subscriptions,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,aligned,g25_0,g27_0,g29_0,peers,fanout]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,subscriptions,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,aligned,g25_0,g27_0,g29_0,peers,fanout]
  · simp [u,path,trace,Located,roll,subscriptions,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memAt,peersAt,aligned,g25_0,g27_0,g29_0,peers,fanout]
theorem removeFanout (e : Boundary c s)
    (h : At c s t (c.base+120))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (memberAt : t.readReg64 .x4 = member row)
    (sub : t.readReg64 .x6 = peers row)
    (fanAt : peek t.mem (topic+296) = row.fanout) :
    ∃ u, Segment c.base t (fanouts c cell topic) u ∧ At c s u (c.base+144) ∧
      u.mem = poke (poke t.mem (topic+296) (fanout row)) cell 0 ∧ u.fpsr = t.fpsr ∧ ptr u = cell ∧ arg u = topic ∧ u.readReg64 .x6 = peers row ∧ u.readReg64 .x7 = fanout row := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have first := storeStable (x:=topic+296) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) (fanout row)
  have stable := storeStable (x:=cell) e first (.inr (Args.changing occ (by simp [rowWrite]))) 0
  have imgAfter := loaded e first
  have wAfter := (first.2.2.1 cell 8).trans (e.writes cell (.inr (Args.changing occ (by simp [rowWrite]))))
  have g32_0 := h.stable.2.1 (topic+296) 8 (e.reads (topic+296) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g34_0 := (h.stable.2.2.1 (topic+296) 8).trans (e.writes (topic+296) (.inr (Args.changing occ (by simp [rowWrite]))))
  have g35_0 := (h.stable.2.2.1 (cell) 8).trans (e.writes (cell) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt memberAt sub fanAt imgAfter wAfter aligned g32_0 g34_0 g35_0
  let path : List (Fin 53) := [30, 31, 32, 33, 34, 35]
  have run : Located c.base t path ∧ trace c.base t path = fanouts c cell topic := by
    simp [path,trace,Located,roll,fanouts,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,aligned,g32_0,g34_0,g35_0,peers,fanout]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke (poke t.mem (topic+296) (fanout row)) cell 0 := by
        simp [u,path,trace,Located,roll,fanouts,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,aligned,g32_0,g34_0,g35_0,peers,fanout]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,fanouts,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,aligned,g32_0,g34_0,g35_0,peers,fanout]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,fanouts,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,aligned,g32_0,g34_0,g35_0,peers,fanout]
  · simp [u,path,trace,Located,roll,fanouts,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,memberAt,sub,fanAt,imgAfter,wAfter,aligned,g32_0,g34_0,g35_0,peers,fanout]
theorem tidy (e : Boundary c s)
    (h : At c s t (c.base+144))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (flagsAt : peek t.mem (topic+8) = row.leave.departure.flags)
    (meshAt : peek t.mem (topic+288) = mesh row)
    (sub : t.readReg64 .x6 = peers row)
    (fan : t.readReg64 .x7 = fanout row)
    (gate : ((row.leave.departure.flags ||| peers row) ||| mesh row) ||| fanout row = 0#64) :
    ∃ u, Segment c.base t (testRelease c topic) u ∧ At c s u (c.base+168) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have g36_0 := h.stable.2.1 (topic+8) 8 (e.reads (topic+8) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g37_0 := h.stable.2.1 (topic+288) 8 (e.reads (topic+288) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt flagsAt meshAt sub fan gate aligned g36_0 g37_0
  let path : List (Fin 53) := [36, 37, 38, 39, 40, 41]
  have run : Located c.base t path ∧ trace c.base t path = testRelease c topic := by
    simp [path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
  · simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
theorem retain (e : Boundary c s)
    (h : At c s t (c.base+144))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row)
    (flagsAt : peek t.mem (topic+8) = row.leave.departure.flags)
    (meshAt : peek t.mem (topic+288) = mesh row)
    (sub : t.readReg64 .x6 = peers row)
    (fan : t.readReg64 .x7 = fanout row)
    (gate : ((row.leave.departure.flags ||| peers row) ||| mesh row) ||| fanout row ≠ 0#64) :
    ∃ u, Segment c.base t (testRelease c topic) u ∧ At c s u (c.base+172) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have g36_0 := h.stable.2.1 (topic+8) 8 (e.reads (topic+8) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  have g37_0 := h.stable.2.1 (topic+288) 8 (e.reads (topic+288) (.inr (.inl (Args.containsRow occ (by simp [rowWord,topicWord,cellWord])))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt flagsAt meshAt sub fan gate aligned g36_0 g37_0
  let path : List (Fin 53) := [36, 37, 38, 39, 40, 41]
  have run : Located c.base t path ∧ trace c.base t path = testRelease c topic := by
    simp [path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · apply rebase h.toHeld
      all_goals simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
  · simp [u,path,trace,Located,roll,testRelease,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,flagsAt,meshAt,sub,fan,-BitVec.or_eq_zero_iff,gate,aligned,g36_0,g37_0]
theorem clearUsed (e : Boundary c s)
    (h : At c s t (c.base+168))
    (cellAt : ptr t = cell) (topicAt : arg t = topic) (occ : c.a.atRow cell topic row) :
    ∃ u, Segment c.base t (release c topic) u ∧ At c s u (c.base+172) ∧
      u.mem = poke t.mem topic 0 ∧ u.fpsr = t.fpsr ∧ ptr u = cell ∧ arg u = topic := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have stable := storeStable (x:=topic) e h.stable (.inr (Args.changing occ (by simp [rowWrite]))) 0
  have g42_0 := (h.stable.2.2.1 (topic) 8).trans (e.writes (topic) (.inr (Args.changing occ (by simp [rowWrite]))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,fanout,-BitVec.or_eq_zero_iff] at ip sp live img cellAt topicAt aligned g42_0
  let path : List (Fin 53) := [42]
  have run : Located c.base t path ∧ trace c.base t path = release c topic := by
    simp [path,trace,Located,roll,release,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,aligned,g42_0,peers,fanout]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke t.mem topic 0 := by
        simp [u,path,trace,Located,roll,release,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,aligned,g42_0,peers,fanout]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,release,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,aligned,g42_0,peers,fanout]
    all_goals simp [u,path,trace,Located,roll,release,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,aligned,g42_0,peers,fanout]
  · simp [u,path,trace,Located,roll,release,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,cellAt,topicAt,aligned,g42_0,peers,fanout]

end Libp2p.GossipPeerDown.ARM64
