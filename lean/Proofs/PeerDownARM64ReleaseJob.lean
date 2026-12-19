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


theorem releaseJob (e : Boundary c s) (h : At c s t (c.base+208))
    (state : ptr t = c.a.state) (req : arg t = c.a.request) (peer : t.readReg64 .x2 = c.a.peer)
    (old : Original c.a (peek t.mem)) :
    ∃ u, Segment c.base t (releaseJobEvents c) u ∧ Held c s u ∧ u.pc = c.base-57824 ∧ u.sp = c.frame ∧
      u.mem = (poke t.mem (c.frame+48) (word c.a.q.release.count)) ∧ u.fpsr = t.fpsr ∧ ptr u = c.work ∧ arg u = c.a.child.cell ∧ u.readReg64 .x2 = c.a.peer ∧ u.readReg64 .lr = c.base+232 := by
  have ip := h.ipAt
  have sp := h.stack
  have live := h.live
  have img := loaded e h.stable
  have g52_0 := h.stable.2.1 (c.a.request+16) 8 (e.reads (c.a.request+16) (.inr (.inr (.inl (.inr (.inr (.inl rfl)))))))
  have g52_1 := h.stable.2.1 (c.a.request+24) 8 (e.reads (c.a.request+24) (.inr (.inr (.inl (.inr (.inr (.inr (.inl rfl))))))))
  have g54_0 := (h.stable.2.2.1 (c.frame+48) 8).trans (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have d54_0 := storeStable (x:=c.frame+48) e h.stable (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (word c.a.q.release.count)
  have img54 := loaded e d54_0
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have rows := old.count
  have n := rowCount c.a
  have off := old.cell
  simp [word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29] at ip sp live img state req peer rows n off g52_0 g52_1 g54_0 img54 aligned
  let path : List (Fin 61) := [52, 53, 54, 55, 56, 57]
  have run : Located c.base t path ∧ trace c.base t path = releaseJobEvents c := by
    simp [path,trace,Located,roll,releaseJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,rows,n,off,g52_0,g52_1,g54_0,img54,aligned,GossipPeerDown.Args.cell,Args.child]
  let u := roll c.base t path
  have memory : u.mem = (poke t.mem (c.frame+48) (word c.a.q.release.count)) := by
    simp [u,path,trace,Located,roll,releaseJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,rows,n,off,g52_0,g52_1,g54_0,img54,aligned,GossipPeerDown.Args.cell,Args.child]
  have stable : Stable c.owned s.mem u.mem := memory.symm ▸ d54_0
  have held : Held c s u := by
    apply move h.toHeld _ stable
    all_goals simp [u,path,trace,Located,roll,releaseJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,rows,n,off,g52_0,g52_1,g54_0,img54,aligned,GossipPeerDown.Args.cell,Args.child]
    have excl : ∀ j : BitVec 5, 16 ≤ j.toNat → j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 := by decide
    intro j hj h29 h30
    obtain ⟨a,b,d,f,g,k,l,m⟩ := excl j hj
    simp only [if_neg a,if_neg b,if_neg d,if_neg f,if_neg g,if_neg k,if_neg l,if_neg m,if_neg h29,if_neg h30]
  refine ⟨u,run.2 ▸ run.1.run,held,?_,?_,memory,?_⟩
  all_goals simp [u,path,trace,Located,roll,releaseJobEvents,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.work,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.lr,Reg.x29,ip,sp,live,img,state,req,peer,rows,n,off,g52_0,g52_1,g54_0,img54,aligned,GossipPeerDown.Args.cell,Args.child]
theorem releaseJobFrame (e : Boundary c s) (slots : Slots c s t.mem)
    (mem : u.mem = (poke t.mem (c.frame+48) (word c.a.q.release.count))) :
    Stable c.stackBytes t.mem u.mem ∧ Slots c s u.mem ∧
    peek u.mem (c.frame+48) = word c.a.q.release.count := by
  have d0 := unchanged t.mem c.stackBytes
  have d1 := d0.word (p:=c.frame+48) (v:=word c.a.q.release.count) (fun b hb =>
    e.slot _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) b ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  refine ⟨mem.symm ▸ d1,⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩,?_ ⟩
  all_goals rw [mem]
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inl rfl)),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.fp
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+8) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inl rfl))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.link
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+16) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inl rfl)))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.state
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+24) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inl rfl))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.request
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+32) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.actions
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+40) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),writeView,if_neg (by unfold Call.frame; bv_omega)]
    exact slots.peer
  · rw [loadStore (m:=t.mem) (x:=c.frame+48) (y:=c.frame+48) e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),writeView,if_pos rfl]

end Libp2p.PeerDown.ARM64
