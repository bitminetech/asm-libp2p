import Proofs.OnUnsubscribeARM64Sending

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem releaseTopic (e : Boundary c s)
    (h : AnnounceDone c s t i) (yes : active c.a.q i) (test : release c.a i t.mem) :
    ∃ u, Segment c.base t (tidyEvents c i ++ clearEvents c i) u ∧ At c s u (c.base+392) ∧
      tidy c.a i (published c s i) (project c.a u.mem) := by
  have hi := targetBound yes.1
  have bits : t.mem.read64 (c.a.topic i+8) ||| t.mem.read64 (c.a.topic i+312) ||| t.mem.read64 (c.a.topic i+288) ||| t.mem.read64 (c.a.topic i+296) = 0#64 :=
    (TopicTidy.gate _ _ _ _).mpr test
  have data : ∃ j, active c.a.q j ∧ (c.a.topic i = c.a.topic j+8 ∨ c.a.topic i = c.a.topic j) :=
    ⟨i,yes,.inr rfl⟩
  let a := t.mem.write64 (c.a.topic i) 0
  have saved : Slots c s a := savedData e h.saved (fun _ => Args.edit e.geometry data)
  have prior : tidy c.a i (published c s i) (project c.a a) := by
    refine ⟨_,h.prior,?_⟩
    rw [if_pos test]
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have val24 := h.rack.place
  have grantval24 := (h.frame).read (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have read8 := (h.frame).read (c.a.topic i+8) 8 (e.reads (c.a.topic i+8) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))
  have read312 := (h.frame).read (c.a.topic i+312) 8 (e.reads (c.a.topic i+312) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inl rfl))))⟩))))))
  have read288 := (h.frame).read (c.a.topic i+288) 8 (e.reads (c.a.topic i+288) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inl rfl)))))⟩))))))
  have read296 := (h.frame).read (c.a.topic i+296) 8 (e.reads (c.a.topic i+296) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inr rfl)))))⟩))))))
  let w := poke t.mem (c.a.topic i) 0
  have fr : Same c s w := Same.writeAt e h.frame (.inr data) _
  have val : view w = a := writeView _ _ _
  have grant0 := (h.frame).write (c.a.topic i) 8 (e.writes (c.a.topic i) (.inr data))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at aipAt astack alive loaded0 aligned0 val24 grantval24 read8 read312 read288 read296 grant0 bits
  let path : List (Fin 101) := [88, 89, 90, 91, 92, 93, 94, 95, 96, 97]
  have run : Located c.base t path ∧ trace c.base t path = (tidyEvents c i ++ clearEvents c i) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits]
  let u := roll c.base t path
  have mem : u.mem = w := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits]
  have eq : u.mem = a := by rw [mem];exact val
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem];exact fr,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact prior⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits] using h.keep.1,?_,?_⟩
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
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      tidyEvents,clearEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,w,
      aipAt,astack,alive,loaded0,aligned0,val24,grantval24,read8,read312,read288,read296,grant0,bits]

end Libp2p.OnUnsubscribe.ARM64
