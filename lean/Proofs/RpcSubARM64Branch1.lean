import Models.RpcSubARM64Events
import Proofs.OnStreamCloseARM64Ready
import Proofs.StreamAppendARM64Steps
import Proofs.RpcSubARM64Scratch

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


private theorem testSentinel (a : Word) :
    (AddWithCarry64 a 1#64 false).2.z = (a == 18446744073709551615#64) :=
  StreamAppend.ARM64.cmn_zero a


theorem topicDoneYes (e : Boundary c s) (h : At c s t (c.base+240)) :
    ∃ u, Segment c.base t (topicDoneEvents c) u ∧ At c s u (c.base+108) ∧
      u.mem = t.mem := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image
  let path : List (Fin 242) := [60]
  have run : Located c.base t path ∧ trace c.base t path = (topicDoneEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      topicDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]


theorem nonScalarYes (e : Boundary c s) (h : At c s t (c.base+244))
    (in6 : t.readReg64 .x6 = x) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base t (nonScalarEvents c) u ∧ At c s u (c.base+108) ∧
      u.mem = t.mem := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in6 ok
  let path : List (Fin 242) := [61, 62]
  have run : Located c.base t path ∧ trace c.base t path = (nonScalarEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]

theorem nonScalarNo (e : Boundary c s) (h : At c s t (c.base+244))
    (in6 : t.readReg64 .x6 = x) (ok : x = 0#64) :
    ∃ u, Segment c.base t (nonScalarEvents c) u ∧ At c s u (c.base+252) ∧
      u.mem = t.mem ∧
      u.readReg64 .x5 = t.readReg64 .x5 ∧
      u.readReg64 .x7 = t.readReg64 .x7 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in6 ok
  let path : List (Fin 242) := [61, 62]
  have run : Located c.base t path ∧ trace c.base t path = (nonScalarEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      nonScalarEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in6,ok]


theorem partialOptionYes (e : Boundary c s) (h : At c s t (c.base+252))
    (in5 : t.readReg64 .x5 = x) (ok : x ≠ 1#64) :
    ∃ u, Segment c.base t (partialOptionEvents c) u ∧ At c s u (c.base+280) ∧
      u.mem = t.mem ∧
      u.readReg64 .x5 = t.readReg64 .x5 ∧
      u.readReg64 .x7 = t.readReg64 .x7 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in5 ok
  let path : List (Fin 242) := [63, 64]
  have run : Located c.base t path ∧ trace c.base t path = (partialOptionEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]

theorem partialOptionNo (e : Boundary c s) (h : At c s t (c.base+252))
    (in5 : t.readReg64 .x5 = x) (ok : x = 1#64) :
    ∃ u, Segment c.base t (partialOptionEvents c) u ∧ At c s u (c.base+260) ∧
      u.mem = t.mem ∧
      u.readReg64 .x7 = t.readReg64 .x7 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in5 ok
  let path : List (Fin 242) := [63, 64]
  have run : Located c.base t path ∧ trace c.base t path = (partialOptionEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      partialOptionEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in5,ok]


theorem cancelYes (e : Boundary c s) (h : At c s t (c.base+260))
    (in7 : t.readReg64 .x7 = x) (ok : x = 0#64) :
    ∃ u, Segment c.base t (cancelEvents c) u ∧ At c s u (c.base+272) ∧
      u.mem = t.mem ∧
      u.readReg64 .x7 = t.readReg64 .x7 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in7 ok
  let path : List (Fin 242) := [65, 66]
  have run : Located c.base t path ∧ trace c.base t path = (cancelEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]

theorem cancelNo (e : Boundary c s) (h : At c s t (c.base+260))
    (in7 : t.readReg64 .x7 = x) (ok : x ≠ 0#64) :
    ∃ u, Segment c.base t (cancelEvents c) u ∧ At c s u (c.base+268) ∧
      u.mem = t.mem := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image in7 ok
  let path : List (Fin 242) := [65, 66]
  have run : Located c.base t path ∧ trace c.base t path = (cancelEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      cancelEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live,in7,ok]


theorem subDoneYes (e : Boundary c s) (h : At c s t (c.base+276)) :
    ∃ u, Segment c.base t (subDoneEvents c) u ∧ At c s u (c.base+108) ∧
      u.mem = t.mem := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image
  let path : List (Fin 242) := [69]
  have run : Located c.base t path ∧ trace c.base t path = (subDoneEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      subDoneEvents,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,testSentinel,
      image,h.ipAt,h.stack,h.live]


end Libp2p.RpcSub.ARM64
