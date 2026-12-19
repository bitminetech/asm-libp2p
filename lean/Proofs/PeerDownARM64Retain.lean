import Proofs.PeerDownARM64Choose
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


theorem deadline (e : Boundary c s) (h : At c s t (c.base+168))
    (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer) (delay : t.readReg64 .x4 = c.a.q.retention)
    (old : Original c.a (peek t.mem)) :
    ∃ u, Segment c.base t (deadlineEvents c) u ∧ At c s u (c.base+184) ∧
      u.mem = (poke t.mem (c.a.peer+152) (expiry c.a.q)) ∧ u.fpsr = t.fpsr ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .x3 = (1#32 ++ c.a.q.generation) := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g42_0 := h.stable.2.1 (c.a.request+8) 8 (e.reads (c.a.request+8) (.inr (.inr (.inl (.inr (.inl rfl))))))
  have g44_0 := (h.stable.2.2.1 (c.a.peer+152) 8).trans (e.writes (c.a.peer+152) (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))))
  have d44_0 := storeStable (x:=c.a.peer+152) e h.stable (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))) (expiry c.a.q)
  have img44 := loaded e d44_0
  have g45_0 := d44_0.2.1 (c.a.peer) 8 (e.reads (c.a.peer) (.inr (.inl (.inl (.inl (.inl rfl))))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have gen : peek (poke t.mem (c.a.peer+152) (expiry c.a.q)) c.a.peer = (1#32 ++ c.a.q.generation) := by
    rw [loadStore (m:=t.mem) (x:=c.a.peer+152) (y:=c.a.peer) e
      (.inr (.inl (.inr (.inr (.inr (.inr rfl)))))) (.inr (.inl (.inl (.inl (.inl rfl))))),writeView,if_neg (by bv_omega)]
    exact old.generation
  have now := old.now
  simp [expiry,word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img gen now req peer delay g42_0 g44_0 img44 g45_0 aligned
  let path : List (Fin 61) := [42, 43, 44, 45]
  have run : Located c.base t path ∧ trace c.base t path = deadlineEvents c := by
    simp [path,trace,Located,roll,deadlineEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,gen,now,req,peer,delay,g42_0,g44_0,img44,g45_0,aligned,expiry]
  let u := roll c.base t path
  have memory : u.mem = (poke t.mem (c.a.peer+152) (expiry c.a.q)) := by
    simp [u,path,trace,Located,roll,deadlineEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,gen,now,req,peer,delay,g42_0,g44_0,img44,g45_0,aligned,expiry]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d44_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,deadlineEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,gen,now,req,peer,delay,g42_0,g44_0,img44,g45_0,aligned,expiry]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,deadlineEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,gen,now,req,peer,delay,g42_0,g44_0,img44,g45_0,aligned,expiry]

theorem maskGen (e : Boundary c s) (h : At c s t (c.base+184))
    (raw : Word) (peer : t.readReg64 .x2 = c.a.peer) (value : t.readReg64 .x3 = raw) :
    ∃ u, Segment c.base t (maskGenEvents c) u ∧ At c s u (c.base+192) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .x3 = ((raw + 1) &&& 4294967295) := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img peer value aligned
  let path : List (Fin 61) := [46, 47]
  have run : Located c.base t path ∧ trace c.base t path = maskGenEvents c := by
    simp [path,trace,Located,roll,maskGenEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,aligned]
  let u := roll c.base t path
  have memory : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,maskGenEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,aligned]
  have stable : Stable c.owned s.mem u.mem := by rw [memory];exact h.stable
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,maskGenEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,aligned]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,maskGenEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,aligned]

theorem markRetained (e : Boundary c s) (h : At c s t (c.base+192))
    (raw : Word) (peer : t.readReg64 .x2 = c.a.peer) (value : t.readReg64 .x3 = raw) :
    ∃ u, Segment c.base t (markRetainedEvents c) u ∧ At c s u (c.base+200) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .x3 = raw + 8589934592 := by
  let path : List (Fin 61) := [48,49]
  have img := loaded e h.stable
  have loc : Located c.base t path :=
    ⟨h.ipAt,h.live,img,True.intro,rfl,h.live,img,True.intro,True.intro⟩
  have logged : trace c.base t path = markRetainedEvents c := by
    change (t.pc,[]) :: [(c.base+196,[])] = _
    rw [h.ipAt];rfl
  let u := roll c.base t path
  have held : Held c s u := by
    apply move h.toHeld
    · exact h.live
    · exact h.stable
    · rfl
    · intro j hj _ _
      have a : j ≠ 3#5 := by bv_omega
      have b : j ≠ 4#5 := by bv_omega
      simp only [u,path,roll,scalar,State.setPC,State.writeReg64,State.readReg64,RegFile.write,
        RegFile.read,Reg.x3,Reg.x4,if_neg a,if_neg b,show (3#5 == 31#5) = false by decide,show (4#5 == 31#5) = false by decide,Bool.false_eq_true,if_false]
    · intros;rfl
  refine ⟨u,logged ▸ loc.run,⟨held,rfl,h.stack⟩,rfl,rfl,peer,?_⟩
  exact congrArg (fun x : Word => x + 8589934592) value

theorem advanceHeader (e : Boundary c s) (h : At c s t (c.base+184))
    (raw : Word) (peer : t.readReg64 .x2 = c.a.peer) (value : t.readReg64 .x3 = raw) :
    ∃ u, Segment c.base t (advanceHeaderEvents c) u ∧ At c s u (c.base+200) ∧
      u.mem = t.mem ∧ u.fpsr = t.fpsr ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .x3 = ((raw + 1) &&& 4294967295) + 8589934592 := by
  obtain ⟨v,f,hv,mv,fv,pv,masked⟩ := maskGen e h raw peer value
  obtain ⟨u,g,hu,mu,fu,pu,gen⟩ := markRetained e hv _ pv masked
  exact ⟨u,f.append g,hu,mu.trans mv,fu.trans fv,pu,gen⟩


theorem saveHeader (e : Boundary c s) (h : At c s t (c.base+200))
    (updated : Word) (peer : t.readReg64 .x2 = c.a.peer) (value : t.readReg64 .x3 = updated) :
    ∃ u, Segment c.base t (saveHeaderEvents c) u ∧ At c s u (c.base+232) ∧
      u.mem = (poke t.mem (c.a.peer) (updated)) ∧ u.fpsr = t.fpsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g50_0 := (h.stable.2.2.1 (c.a.peer) 8).trans (e.writes (c.a.peer) (.inr (.inl (.inl rfl))))
  have d50_0 := storeStable (x:=c.a.peer) e h.stable (.inr (.inl (.inl rfl))) (updated)
  have img50 := loaded e d50_0
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [expiry,word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img peer value g50_0 img50 aligned
  let path : List (Fin 61) := [50, 51]
  have run : Located c.base t path ∧ trace c.base t path = saveHeaderEvents c := by
    simp [path,trace,Located,roll,saveHeaderEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,g50_0,img50,aligned]
  let u := roll c.base t path
  have memory : u.mem = (poke t.mem (c.a.peer) (updated)) := by
    simp [u,path,trace,Located,roll,saveHeaderEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,g50_0,img50,aligned]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d50_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,saveHeaderEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,g50_0,img50,aligned]
  refine ⟨u,run.2 ▸ run.1.run,⟨held,?_,?_⟩,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,saveHeaderEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,peer,value,g50_0,img50,aligned]

theorem retain (e : Boundary c s) (h : At c s t (c.base+168))
    (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer) (delay : t.readReg64 .x4 = c.a.q.retention)
    (old : Original c.a (peek t.mem)) (on : retained c.a.q) :
    ∃ u, Segment c.base t (retainEvents c) u ∧ At c s u (c.base+232) ∧
      u.mem = (poke (poke t.mem (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q)) ∧ u.fpsr = t.fpsr := by
  obtain ⟨v,f,hv,mv,flags,ptrAt,raw⟩ := deadline e h req peer delay old
  obtain ⟨w,g,hw,mw,fw,pw,val⟩ := advanceHeader e hv _ ptrAt raw
  have updated := val.trans (nextHeader c.a.q on)
  obtain ⟨u,k,hu,mu,ctl⟩ := saveHeader e hw _ pw updated
  rw [mw,mv] at mu
  exact ⟨u,f.append (g.append k),hu,mu,ctl.trans (fw.trans flags)⟩

theorem retainFrame (_e : Boundary c s)
    (mem : u.mem = (poke (poke t.mem (c.a.peer+152) (expiry c.a.q)) (c.a.peer) (nextSlot c.a.q))) :
    Stable c.a.cleaned t.mem u.mem := by
  have d0 := unchanged t.mem c.a.cleaned
  have d1 := d0.word (p:=c.a.peer+152) (v:=expiry c.a.q) (fun b hit =>
    Args.cleanWord (.inr (.inr (.inr (.inr rfl)))) ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  have d2 := d1.word (p:=c.a.peer) (v:=nextSlot c.a.q) (fun b hit =>
    Args.cleanWord (.inl rfl) ⟨hit.choose.val,hit.choose.isLt,hit.choose_spec⟩)
  exact mem.symm ▸ d2

end Libp2p.PeerDown.ARM64
