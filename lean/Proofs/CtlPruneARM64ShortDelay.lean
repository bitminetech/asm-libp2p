import Models.CtlPruneARM64Cases
import Proofs.CtlPruneARM64Advance

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem shortDelayPath (e : Boundary c s) (h : Advanced c s t pos f)
    (_cond1 : ¬ ((answer c pos).key >>> 3 = 1#64))
    (cond3 : (answer c pos).key >>> 3 = 3#64)
    (cond4 : (answer c pos).key &&& 7#64 = 0#64)
    (cond5 : (answer c pos).value < 86400#64) :
    ∃ u, Segment c.base t (shortDelayEvents c) u ∧
      Cursor c s u (pos+(answer c pos).next.toNat) {f with delay := duration (answer c pos).value} := by
  have item1 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  let a1 := t.mem.write64 (c.frame+72) (duration (answer c pos).value)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a t.mem a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let w1 := poke t.mem (c.frame+72) (duration (answer c pos).value)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have aold := h.old
  have afield := h.field
  have awire := h.wire
  have avalue := h.value
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have write1 := (h.frame).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl item1))
  have code1 := loaded e ok1
  have t5 : ¬ 86400 ≤ (answer c pos).value.toNat := by
    have limits := cond5; rw [BitVec.lt_def] at limits; simp at limits; omega
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,a1,duration,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega] at aipAt astack alive aold afield awire avalue loaded0 aligned0 write1 code1
  let path : List (Fin 105) := [36, 37, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56]
  have run : Located c.base t path ∧ trace c.base t path = shortDelayEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1]
  let u := roll c.base t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1]
  have eq : u.mem = a1 := by
    rw [mem]
    simp only [w1,a1,writeView,poke]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact ok1,?_,by rw [eq]; exact h.saved.delayWords e pos⟩,?_,?_⟩,by rw [eq]; exact still1⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1] using h.keep.1,?_,?_⟩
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
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      shortDelayEvents,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,view,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,aligned0,write1,code1]

end Libp2p.CtlPrune.ARM64
