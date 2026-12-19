import Proofs.OnUnsubscribeARM64Tracking

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c s) : Inputs c.a s.mem.read64 s.mem.read8 := by
  exact e.inputs

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ Starting c s t := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hstate := e.state
  have hnow := e.now
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  let m0 := poke s.mem (c.frame) (s.readReg64 .x29)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl (.inl rfl)) _
  have u0 : Untouched c.a s.mem (view m0) :=
    (localUntouched e s.mem (.inl rfl) _)
  have wr0 := (e.writes (c.frame) (.inl (.inl rfl)))
  let m1 := poke m0 (c.frame+8) (c.caller)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl (.inr (.inl rfl))) _
  have u1 : Untouched c.a s.mem (view m1) :=
    u0.trans (localUntouched e m0 (.inr (.inl rfl)) _)
  have wr1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have image1 := loaded e f1
  let m2 := poke m1 (c.frame+16) (c.a.state)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inl (.inr (.inr (.inl rfl)))) _
  have u2 : Untouched c.a s.mem (view m2) :=
    u1.trans (localUntouched e m1 (.inr (.inr (.inl rfl))) _)
  have wr2 := (f1).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have image2 := loaded e f2
  let m3 := poke m2 (c.frame+112) (c.a.now)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))) _
  have u3 : Untouched c.a s.mem (view m3) :=
    u2.trans (localUntouched e m2 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) _)
  have wr3 := (f2).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))))
  have hs : Slots c s (view m3) := by
    simp only [m0,m1,m2,m3,writeView]
    refine ⟨?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+112) (c.frame) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedWord e _ (c.frame+16) (c.frame) _ (.inr (.inr (.inl rfl))) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedWord e _ (c.frame+8) (c.frame) _ (.inr (.inl rfl)) (.inl rfl) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedWord e _ (c.frame+112) (c.frame+8) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]),
          savedWord e _ (c.frame+16) (c.frame+8) _ (.inr (.inr (.inl rfl))) (.inr (.inl rfl)) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedWord e _ (c.frame+112) (c.frame+16) _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))) (.inr (.inr (.inl rfl))) (by simp [BitVec.add_assoc]),
          savedHere]
    · rw [savedHere]
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m0,m1,m2,m3] at hstart hlive hinput hstate hnow hsp hlink hcode alignstack alignframe wr0 wr1 image1 wr2 image2 wr3
  let path : List (Fin 101) := [0, 1, 2, 3]
  have run : Located c.base s path ∧ trace c.base s path = (leadEvents c) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]
  let t := roll c.base s path
  have mem : t.mem = m3 := by simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]
  refine ⟨t,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact f3,?_,by rw [mem];exact hs⟩,?_,?_⟩,
    by rw [mem];exact (initialData e).keep e.geometry u3,by rw [mem]; exact u3⟩,?_,?_⟩
  · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]
  · refine ⟨by simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
          j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]
  all_goals simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,
      hstart,hlive,hinput,hstate,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3]

end Libp2p.OnUnsubscribe.ARM64
