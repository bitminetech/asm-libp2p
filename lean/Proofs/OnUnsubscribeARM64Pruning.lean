import Proofs.OnUnsubscribeARM64Position

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

structure Pruning (c : Call) (s t : State) (i j : Nat) : Prop extends Held c s t where
  rack : Pending c t.mem i j
  prior : beforeRow c s i j (project c.a t.mem)
  site : PruneSite c t

structure PruneDone (c : Call) (s t : State) (i j : Nat) : Prop extends At c s t (c.base+272) where
  rack : Pending c t.mem i j
  prior : afterPrune c s i j (project c.a t.mem)

theorem invokePrune (e : Boundary c s) (h : Joined c s t i j) :
    ∃ u, Segment c.base t (pruneEvents c) u ∧ Pruning c s u i j := by
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a1 := t.mem.write64 (c.frame+32) (c.a.cell i j)
  have intact1 : Untouched c.a t.mem a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a t.mem a1 := intact1
  let w1 := poke t.mem (c.frame+32) (c.a.cell i j)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView,view,poke]
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.peers - j))
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a t.mem a2 := (intact1.trans intact2)
  let w2 := poke w1 (c.frame+48) (word (c.a.q.peers - j))
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView,view,poke]
  have item3 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let a3 := a2.write64 (c.frame+80) (word j)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a t.mem a3 := ((intact1.trans intact2).trans intact3)
  let w3 := poke w2 (c.frame+80) (word j)
  have ok3 : Same c s w3 := Same.writeAt e ok2 (.inl item3) _
  have eq3 : view w3 = a3 := by simp only [w1,a1,w2,a2,w3,a3,writeView,view,poke]
  have val65 : a3.read64 (c.frame+16) = c.a.state := by
    unfold a3 a2 a1
    rw [savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
        savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
    exact h.saved.state
  rw [← eq3] at val65
  have saved : Slots c s a3 := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+80) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inl rfl) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.fp
    · rw [savedWord e _ (c.frame+80) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+80) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+80) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.saved.now
  have rack : Pending c a3 i j := by
    unfold a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+80) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+80) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+80) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+80) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+80) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+80) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame+80) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.time
    · rw [savedWord e _ (c.frame+80) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+32) (c.frame+104) _ (.inr (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide)]
      exact h.rack.duration
    · rw [savedWord e _ (c.frame+80) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedWord e _ (c.frame+48) (c.frame+32) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (.inr (.inr (.inr (.inr (.inl rfl))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+80) (c.frame+48) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by simp [BitVec.add_assoc,BitVec.sub_eq_add_neg]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : beforeRow c s i j (project c.a a3) := by
    rw [← data3.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aindex := h.index
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have wr1 := (h.frame).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl item1))
  have im1 := loaded e ok1
  have wr2 := (ok1).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl item2))
  have im2 := loaded e ok2
  have wr3 := (ok2).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl item3))
  have im3 := loaded e ok3
  have gr65 := (ok3).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,a1,w2,a2,w3,a3,view,Args.stride] at aipAt astack alive acell aindex aremaining loaded0 aligned0 wr1 im1 wr2 im2 wr3 im3 gr65 val65
  let path : List (Fin 101) := [62, 63, 64, 65, 66, 67]
  have run : Located c.base t path ∧ trace c.base t path = (pruneEvents c) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65]
  let u := roll c.base t path
  have mem : u.mem = w3 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65]
  have eq : u.mem = a3 := by rw [mem]; exact eq3
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem];exact ok3,?_,by rw [eq];exact saved⟩,
    by rw [eq];exact rack,by rw [eq];exact prior,⟨?_,?_,?_,?_,?_⟩⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      pruneEvents,w1,a1,w2,a2,w3,a3,view,Args.stride,Call.pruneRet,
      aipAt,astack,alive,acell,aindex,aremaining,loaded0,aligned0,wr1,im1,wr2,im2,wr3,im3,gr65,val65]

end Libp2p.OnUnsubscribe.ARM64
