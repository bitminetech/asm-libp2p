import Proofs.OnUnsubscribeARM64Column

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

structure Limits (c : Call) (s t : State) (i : Nat) : Prop extends At  c s t (c.base+232) where
  header : Header c.a t.mem
  prior : begun c.a s.mem i (project c.a t.mem)
  rack : Ready c t.mem i
  cell : t.readReg64 .x0 = c.a.cell i 0
  index : t.readReg64 .x3 = 0#64
  remaining : t.readReg64 .x5 = word c.a.q.peers

theorem fill3 (e : Boundary c s) (h : Column c s t i) :
    ∃ u, Segment c.base t (limitsEvents c) u ∧ Limits c s u i := by
  have val52 : t.mem.read64 (c.frame+112) = c.a.now := by
    skip
    exact h.saved.now
  have val53 := h.header.now
  have item1 : c.localWord (c.frame+96) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))
  let a1 := t.mem.write64 (c.frame+96) (c.a.q.now)
  have intact1 : Untouched c.a t.mem a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a t.mem a1 := intact1
  have header1 := h.header.keep e.geometry data1
  let w1 := poke t.mem (c.frame+96) (c.a.q.now)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView,view,poke]
  have val55 := header1.duration
  rw [← eq1] at val55
  have item2 : c.localWord (c.frame+104) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))
  let a2 := a1.write64 (c.frame+104) (c.a.q.duration)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a t.mem a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  let w2 := poke w1 (c.frame+104) (c.a.q.duration)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView,view,poke]
  have saved : Slots c s a2 := by
    unfold a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.fp
    · rw [savedWord e _ (c.frame+104) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+104) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+104) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Ready c a2 i := by
    unfold a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+104) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.place
    · rw [savedWord e _ (c.frame+104) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.which
    · rw [savedWord e _ (c.frame+104) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.offset
    · rw [savedWord e _ (c.frame+104) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.first
    · rw [savedWord e _ (c.frame+104) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+64) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.total
    · rw [savedWord e _ (c.frame+104) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+96) (c.frame+40) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.rack.stride
    · rw [savedWord e _ (c.frame+104) (c.frame+96) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a s.mem i (project c.a a2) := by
    rw [← data2.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have aptr := h.ptr
  have aremaining := h.remaining
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have gr52 := (h.frame).read (c.frame+112) 8 (e.reads (c.frame+112) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))))
  have gr53 := (h.frame).read (c.a.now) 8 (e.reads (c.a.now) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have wr1 := (h.frame).write (c.frame+96) 8 (e.writes (c.frame+96) (.inl item1))
  have im1 := loaded e ok1
  have gr55 := (ok1).read (c.a.state+840) 8 (e.reads (c.a.state+840) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  have wr2 := (ok1).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl item2))
  have im2 := loaded e ok2
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,a1,w2,a2,view,Args.stride] at aipAt astack alive acell aptr aremaining loaded0 aligned0 gr52 val52 gr53 val53 wr1 im1 gr55 val55 wr2 im2
  let path : List (Fin 101) := [52, 53, 54, 55, 56, 57]
  have run : Located c.base t path ∧ trace c.base t path = (limitsEvents c) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2]
  let u := roll c.base t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2]
  have eq : u.mem = a2 := by rw [mem]; exact eq2
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact ok2,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header2,by rw [eq];exact prior,by rw [eq];exact rack,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2] using h.keep.1,?_,?_⟩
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
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      limitsEvents,w1,a1,w2,a2,view,Args.stride,
      aipAt,astack,alive,acell,aptr,aremaining,loaded0,aligned0,gr52,val52,gr53,val53,wr1,im1,gr55,val55,wr2,im2]

end Libp2p.OnUnsubscribe.ARM64
