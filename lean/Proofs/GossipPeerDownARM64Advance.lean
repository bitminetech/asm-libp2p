import Proofs.GossipPeerDownARM64Row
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
set_option maxHeartbeats 1000000


variable {cell topic count : Word} {row : Row}

theorem remaining (e : Boundary c s) (slots : Slots c s m cell topic count) :
    peek (poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (c.frame+40) = count := by
  rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
  exact slots.left

theorem advancedSlots (e : Boundary c s) (slots : Slots c s m cell topic count) :
    Slots c s (poke (poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (c.frame+40) (count-1)) (cell+64) (topic+456) (count-1) := by
  constructor
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.fp
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.time
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.cfg
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_pos rfl]
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=m) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_pos rfl]
  · rw [loadStore (m:=poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (x:=c.frame+40) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    rw [loadStore (m:=poke (m) (c.frame+48) (cell+64)) (x:=c.frame+56) (y:=c.frame+56) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))),writeView,if_pos rfl]

theorem advancing (e : Boundary c s) (cell topic count : Word) :
    Stable c.stackBytes m (poke (poke (poke (m) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (c.frame+40) (count-1)) := by
  have d0 := unchanged m c.stackBytes
  have d1 := d0.word (p:=c.frame+48) (v:=cell+64) (fun b hb => e.slot _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d2 := d1.word (p:=c.frame+56) (v:=topic+456) (fun b hb => e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  have d3 := d2.word (p:=c.frame+40) (v:=count-1) (fun b hb => e.slot _ (.inr (.inr (.inr (.inr (.inl rfl))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  exact d3

theorem advanced (e : Boundary c s)
    (h : At c s t (c.base+172))
    (cellAt : ptr t = cell) (topicAt : arg t = topic)
    (slots : Slots c s t.mem cell topic count) :
    ∃ u, Segment c.base t (advance c) u ∧ At c s u (c.base+52) ∧
      u.mem = poke (poke (poke (t.mem) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (c.frame+40) (count-1) ∧ u.fpsr = t.fpsr := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have left := remaining e slots
  have a0 := storeStable (x:=c.frame+48) e h.stable (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (cell+64)
  have i0 := loaded e a0
  have a1 := storeStable (x:=c.frame+56) e a0 (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))) (topic+456)
  have i1 := loaded e a1
  have a2 := storeStable (x:=c.frame+40) e a1 (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))) (count-1)
  have i2 := loaded e a2
  have gr := a1.2.1 (c.frame+40) 8 (e.reads _ (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have gw := (a1.2.2.1 (c.frame+40) 8).trans (e.writes _ (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have stable := a2
  have g45_0 := (h.stable.2.2.1 (c.frame+48) 8).trans (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have g45_1 := (h.stable.2.2.1 (c.frame+56) 8).trans (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))
  have g46_0 := h.stable.2.1 (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have g48_0 := (h.stable.2.2.1 (c.frame+40) 8).trans (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  simp [word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img left i0 i1 i2 gr gw cellAt topicAt aligned g45_0 g45_1 g46_0 g48_0
  let path : List (Fin 53) := [43, 44, 45, 46, 47, 48, 49]
  have run : Located c.base t path ∧ trace c.base t path = advance c := by
    simp [path,trace,Located,roll,advance,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,left,i0,i1,i2,gr,gw,cellAt,topicAt,aligned,g45_0,g45_1,g46_0,g48_0]
  let u := roll c.base t path
  refine ⟨u,run.2 ▸ run.1.run,?_,?_⟩
  · refine ⟨?_,?_,?_⟩
    · have memory : u.mem = poke (poke (poke (t.mem) (c.frame+48) (cell+64)) (c.frame+56) (topic+456)) (c.frame+40) (count-1) := by
        simp [u,path,trace,Located,roll,advance,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,left,i0,i1,i2,gr,gw,cellAt,topicAt,aligned,g45_0,g45_1,g46_0,g48_0]
      apply move h.toHeld _ (memory.symm ▸ stable)
      all_goals simp [u,path,trace,Located,roll,advance,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,left,i0,i1,i2,gr,gw,cellAt,topicAt,aligned,g45_0,g45_1,g46_0,g48_0]
      have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
      intro j hj h29 h30
      obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
      simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
    all_goals simp [u,path,trace,Located,roll,advance,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,left,i0,i1,i2,gr,gw,cellAt,topicAt,aligned,g45_0,g45_1,g46_0,g48_0]
  · simp [u,path,trace,Located,roll,advance,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,left,i0,i1,i2,gr,gw,cellAt,topicAt,aligned,g45_0,g45_1,g46_0,g48_0]

end Libp2p.GossipPeerDown.ARM64
