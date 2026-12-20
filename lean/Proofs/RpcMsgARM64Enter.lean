import Models.RpcMsgARM64Events
import Proofs.RpcMsgARM64Facts

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c s) : Inputs c.a s.mem.read64 s.mem.read8 := by
  exact e.inputs


theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ At c s t (c.base+28) ∧
      Untouched c.a s.mem t.mem ∧
      t.readReg64 .x0 = c.a.state ∧ t.readReg64 .x1 = c.a.input ∧
      t.readReg64 .x2 = c.a.actions ∧ t.readReg64 .x3 = c.a.now := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hstate := e.state
  have hactions := e.actions
  have hnow := e.now
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have alignrecord := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack-16} : State) (by have := e.alignment; bv_omega)
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  let m0 := poke s.mem (c.frame+624) (s.readReg64 .x29)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl ⟨624,by decide,by decide,by decide,rfl⟩) _
  have u0 : Untouched c.a s.mem (view m0) :=
    (localUntouched e s.mem ⟨624,by decide,by decide,by decide,rfl⟩ _)
  have wr0 := (e.writes (c.frame+624) (.inl ⟨624,by decide,by decide,by decide,rfl⟩))
  let m1 := poke m0 (c.frame+632) (c.caller)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl ⟨632,by decide,by decide,by decide,rfl⟩) _
  have u1 : Untouched c.a s.mem (view m1) :=
    u0.trans (localUntouched e m0 ⟨632,by decide,by decide,by decide,rfl⟩ _)
  have wr1 := (f0).write (c.frame+632) 8 (e.writes (c.frame+632) (.inl ⟨632,by decide,by decide,by decide,rfl⟩))
  have image1 := loaded e f1
  let m2 := poke m1 (c.frame+16) (c.a.state)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inl ⟨16,by decide,by decide,by decide,rfl⟩) _
  have u2 : Untouched c.a s.mem (view m2) :=
    u1.trans (localUntouched e m1 ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have wr2 := (f1).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have image2 := loaded e f2
  let m3 := poke m2 (c.frame+24) (c.a.input)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inl ⟨24,by decide,by decide,by decide,rfl⟩) _
  have u3 : Untouched c.a s.mem (view m3) :=
    u2.trans (localUntouched e m2 ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have wr3 := (f2).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have image3 := loaded e f3
  let m4 := poke m3 (c.frame+32) (c.a.actions)
  have f4 : Same c s m4 := Same.writeAt e f3 (.inl ⟨32,by decide,by decide,by decide,rfl⟩) _
  have u4 : Untouched c.a s.mem (view m4) :=
    u3.trans (localUntouched e m3 ⟨32,by decide,by decide,by decide,rfl⟩ _)
  have wr4 := (f3).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have image4 := loaded e f4
  let m5 := poke m4 (c.frame+40) (c.a.now)
  have f5 : Same c s m5 := Same.writeAt e f4 (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  have u5 : Untouched c.a s.mem (view m5) :=
    u4.trans (localUntouched e m4 ⟨40,by decide,by decide,by decide,rfl⟩ _)
  have wr5 := (f4).write (c.frame+40) 8 (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have image5 := loaded e f5
  have hs : Slots c s (view m5) := by
    simp only [m0,m1,m2,m3,m4,m5,writeView]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+40) (c.frame+624) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨624,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+624) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨624,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+624) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨624,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame+624) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨624,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+632) (c.frame+624) _ ⟨632,by decide,by decide,by decide,rfl⟩ ⟨624,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+40) (c.frame+632) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨632,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+632) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨632,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+632) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨632,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame+632) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨632,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+40) (c.frame+16) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+16) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+24) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedHere]
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m0,m1,m2,m3,m4,m5] at hstart hlive hinput hstate hactions hnow hsp hlink hcode alignrecord alignstack alignframe wr0 wr1 image1 wr2 image2 wr3 image3 wr4 image4 wr5 image5
  let path : List (Fin 253) := [0, 1, 2, 3, 4, 5, 6]
  have run : Located c.base s path ∧ trace c.base s path = (leadEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]
  let t := roll c.base s path
  have mem : t.mem = m5 := by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]
  refine ⟨t,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem];exact f5,?_,by rw [mem];exact hs⟩,?_,?_⟩,
    by rw [mem];exact u5,?_,?_,?_,?_⟩
  · simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]
  · refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,m2,m3,m4,m5,
      hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignrecord,alignstack,alignframe,wr0,wr1,image1,wr2,image2,wr3,image3,wr4,image4,wr5,image5]

end Libp2p.RpcMsg.ARM64
