import Proofs.RpcPartialARM64Shield
import Models.RpcPartialARM64Sites

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary c s) (h : At c s t (c.base+456))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in1 : t.readReg64 .x1 = c.frame+192)
    (in2 : t.readReg64 .x2 = c.frame+464) :
    ∃ u, Segment c.base t (findCallEvents c) u ∧ Held c s u ∧ FindSite c u ∧
    Untouched c.a t.mem u.mem ∧ Beyond c t.mem u.mem := by
  have image := loaded e h.frame
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at in0 in1 in2
  let path : List (Fin 206) := [114]
  have run : Located c.base t path ∧ trace c.base t path = (findCallEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2]
  have site : FindSite c u := by
    constructor
    all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2]
  refine ⟨u,run.2 ▸ run.1.run,⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,
    site,by rw [raw]; exact fun _ _ => rfl,by rw [raw]; exact fun _ _ => rfl⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2] using h.keep.1,?_,?_⟩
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
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      findCallEvents,Call.find,Call.findRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1,in2] using h.keep.2.2 j h0 h1

theorem toReserve (e : Boundary c s) (h : At c s t (c.base+644))
    (in0 : t.readReg64 .x0 = c.a.actions)
    (in1 : t.readReg64 .x1 = c.frame+472) :
    ∃ u, Segment c.base t (reserveCallEvents c) u ∧ Held c s u ∧ ReserveSite c u ∧
    Untouched c.a t.mem u.mem ∧ Beyond c t.mem u.mem := by
  have image := loaded e h.frame
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at in0 in1
  let path : List (Fin 206) := [161]
  have run : Located c.base t path ∧ trace c.base t path = (reserveCallEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1]
  have site : ReserveSite c u := by
    constructor
    all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1]
  refine ⟨u,run.2 ▸ run.1.run,⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,
    site,by rw [raw]; exact fun _ _ => rfl,by rw [raw]; exact fun _ _ => rfl⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1] using h.keep.1,?_,?_⟩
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
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      reserveCallEvents,Call.reserve,Call.reserveRet,BitVec.sub_eq_add_neg,
      image,h.ipAt,h.stack,h.live,in0,in1] using h.keep.2.2 j h0 h1


end Libp2p.RpcPartial.ARM64
