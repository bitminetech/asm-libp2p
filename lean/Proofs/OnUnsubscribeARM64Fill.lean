import Models.OnUnsubscribeARM64Parts
import Proofs.OnUnsubscribeARM64Flag

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

structure Table (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers

structure Layout (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride

structure Ready (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration

structure Pending (c : Call) (m : Arm64.Memory) (i j : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  which : m.read64 (c.frame+88) = word i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  stride : m.read64 (c.frame+40) = c.a.stride
  time : m.read64 (c.frame+96) = c.a.q.now
  duration : m.read64 (c.frame+104) = c.a.q.duration
  cellPos : m.read64 (c.frame+32) = c.a.cell i j
  remaining : m.read64 (c.frame+48) = word (c.a.q.peers - j)
  peer : m.read64 (c.frame+80) = word j

structure Broadcast (c : Call) (m : Arm64.Memory) (i : Nat) : Prop where
  place : m.read64 (c.frame+24) = c.a.topic i
  offset : m.read64 (c.frame+72) = c.a.topic i - c.a.state
  first : m.read64 (c.frame+56) = word c.a.peerStart
  total : m.read64 (c.frame+64) = word c.a.q.peers
  zero80 : m.read64 (c.frame+80) = 0#64
  zero88 : m.read64 (c.frame+88) = 0#64
  zero96 : m.read64 (c.frame+96) = 0#64

structure Filled (c : Call) (s t : State) (i : Nat) : Prop extends At  c s t (c.base+180) where
  header : Header c.a t.mem
  prior : begun c.a s.mem i (project c.a t.mem)
  rack : Table c t.mem i
  cell : t.readReg64 .x0 = word i
  ptr : t.readReg64 .x4 = c.a.state
  remaining : t.readReg64 .x5 = word c.a.q.peers

theorem fill1 (e : Boundary c s) (h : Flagged c s t i) :
    ∃ u, Segment c.base t (tableEvents c) u ∧ Filled c s u i := by
  have item1 : c.localWord (c.frame+24) := (.inr (.inr (.inr (.inl rfl))))
  let a1 := t.mem.write64 (c.frame+24) (c.a.topic i)
  have intact1 : Untouched c.a t.mem a1 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)
  have data1 : Untouched c.a t.mem a1 := intact1
  have header1 := h.header.keep e.geometry data1
  let w1 := poke t.mem (c.frame+24) (c.a.topic i)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView,view,poke]
  have item2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a2 := a1.write64 (c.frame+88) (word i)
  have intact2 : Untouched c.a a1 a2 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)
  have data2 : Untouched c.a t.mem a2 := (intact1.trans intact2)
  have header2 := h.header.keep e.geometry data2
  let w2 := poke w1 (c.frame+88) (word i)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have eq2 : view w2 = a2 := by simp only [w1,a1,w2,a2,writeView,view,poke]
  have val38 : a2.read64 (c.frame+16) = c.a.state := by
    unfold a2 a1
    rw [savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
        savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide)]
    exact h.saved.state
  rw [← eq2] at val38
  have item3 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a3 := a2.write64 (c.frame+72) (c.a.topic i - c.a.state)
  have intact3 : Untouched c.a a2 a3 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item3 _ hx) hy)
  have data3 : Untouched c.a t.mem a3 := ((intact1.trans intact2).trans intact3)
  have header3 := h.header.keep e.geometry data3
  let w3 := poke w2 (c.frame+72) (c.a.topic i - c.a.state)
  have ok3 : Same c s w3 := Same.writeAt e ok2 (.inl item3) _
  have eq3 : view w3 = a3 := by simp only [w1,a1,w2,a2,w3,a3,writeView,view,poke]
  have val41 := header3.start
  rw [← eq3] at val41
  have item4 : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let a4 := a3.write64 (c.frame+56) (word c.a.peerStart)
  have intact4 : Untouched c.a a3 a4 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item4 _ hx) hy)
  have data4 : Untouched c.a t.mem a4 := (((intact1.trans intact2).trans intact3).trans intact4)
  have header4 := h.header.keep e.geometry data4
  let w4 := poke w3 (c.frame+56) (word c.a.peerStart)
  have ok4 : Same c s w4 := Same.writeAt e ok3 (.inl item4) _
  have eq4 : view w4 = a4 := by simp only [w1,a1,w2,a2,w3,a3,w4,a4,writeView,view,poke]
  have val43 := header4.peers
  rw [← eq4] at val43
  have item5 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  let a5 := a4.write64 (c.frame+64) (word c.a.q.peers)
  have intact5 : Untouched c.a a4 a5 :=
    fun y hy => Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item5 _ hx) hy)
  have data5 : Untouched c.a t.mem a5 := ((((intact1.trans intact2).trans intact3).trans intact4).trans intact5)
  have header5 := h.header.keep e.geometry data5
  let w5 := poke w4 (c.frame+64) (word c.a.q.peers)
  have ok5 : Same c s w5 := Same.writeAt e ok4 (.inl item5) _
  have eq5 : view w5 = a5 := by simp only [w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,writeView,view,poke]
  have saved : Slots c s a5 := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame) _ (.inr (.inr (.inr (.inl rfl)))) (.inl rfl) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.fp
    · rw [savedWord e _ (c.frame+64) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+8) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.link
    · rw [savedWord e _ (c.frame+64) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+16) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.state
    · rw [savedWord e _ (c.frame+64) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+112) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+24) (c.frame+112) _ (.inr (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (by simp [BitVec.add_assoc]; try decide)]
      exact h.saved.now
  have rack : Table c a5 i := by
    unfold a5 a4 a3 a2 a1
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+64) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+88) (c.frame+24) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (.inr (.inr (.inr (.inl rfl)))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+72) (c.frame+88) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedWord e _ (c.frame+56) (c.frame+72) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedWord e _ (c.frame+64) (c.frame+56) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by simp [BitVec.add_assoc]; try decide),
          savedHere]
    · rw [savedHere]
  have prior : begun c.a s.mem i (project c.a a5) := by
    rw [← data5.projectEq]
    exact h.prior
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have wr1 := (h.frame).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl item1))
  have im1 := loaded e ok1
  have wr2 := (ok1).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl item2))
  have im2 := loaded e ok2
  have gr38 := (ok2).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have wr3 := (ok2).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl item3))
  have im3 := loaded e ok3
  have gr41 := (ok3).read (c.a.state+1328) 8 (e.reads (c.a.state+1328) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have wr4 := (ok3).write (c.frame+56) 8 (e.writes (c.frame+56) (.inl item4))
  have im4 := loaded e ok4
  have gr43 := (ok4).read (c.a.state+1336) 8 (e.reads (c.a.state+1336) (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have wr5 := (ok4).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl item5))
  have im5 := loaded e ok5
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride] at aipAt astack alive acell atopic loaded0 aligned0 wr1 im1 wr2 im2 gr38 val38 wr3 im3 gr41 val41 wr4 im4 gr43 val43 wr5 im5
  let path : List (Fin 101) := [36, 37, 38, 39, 40, 41, 42, 43, 44]
  have run : Located c.base t path ∧ trace c.base t path = (tableEvents c) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5]
  let u := roll c.base t path
  have mem : u.mem = w5 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5]
  have eq : u.mem = a5 := by rw [mem]; exact eq5
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact ok5,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact header5,by rw [eq];exact prior,by rw [eq];exact rack,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5] using h.keep.1,?_,?_⟩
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
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tableEvents,w1,a1,w2,a2,w3,a3,w4,a4,w5,a5,view,Args.stride,
      aipAt,astack,alive,acell,atopic,loaded0,aligned0,wr1,im1,wr2,im2,gr38,val38,wr3,im3,gr41,val41,wr4,im4,gr43,val43,wr5,im5]

end Libp2p.OnUnsubscribe.ARM64
