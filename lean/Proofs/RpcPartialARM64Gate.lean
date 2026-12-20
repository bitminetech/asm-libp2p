import Models.RpcPartialARM64Events
import Proofs.RpcPartialARM64Scratch

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getConfig (e : Boundary c s)
    (h : At c s t (c.base+24))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in1 : t.readReg64 .x1 = c.a.input)
    (fit6 : c.a.readWord (c.a.state+1216))
    (val4 : t.mem.read64 (c.a.state+1216) = c.a.q.enabled) :
    ∃ u, Segment c.base t (getConfigEvents c) u ∧ At c s u (c.base+28) ∧
      u.mem = t.mem ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x1 = c.a.input ∧
      u.readReg64 .x4 = c.a.q.enabled := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok6 := (h.frame).read (c.a.state+1216) 8 (e.reads (c.a.state+1216) (.inr fit6))
  have get6 : peek t.mem (c.a.state+1216) = c.a.q.enabled := by
    rw [readView]
    exact val4
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in0 in1 ok6 get6
  let path : List (Fin 206) := [6]
  have run : Located c.base t path ∧ trace c.base t path = (getConfigEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6] using h.keep.1,?_,?_⟩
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
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getConfigEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok6,get6]


theorem peerAddress (e : Boundary c s)
    (h : At c s t (c.base+36))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in1 : t.readReg64 .x1 = c.a.input)
    (fit9 : c.a.readWord (c.a.input))
    (val6 : t.mem.read64 (c.a.input) = word c.a.q.peer)
    (fit10 : c.a.readWord (c.a.state+1328))
    (val7 : t.mem.read64 (c.a.state+1328) = word c.a.q.peers) :
    ∃ u, Segment c.base t (peerAddressEvents c) u ∧ At c s u (c.base+64) ∧
      u.mem = t.mem ∧
      u.readReg64 .x1 = c.a.input ∧
      u.readReg64 .x4 = ((word c.a.q.peers + c.a.state) + (word c.a.q.peer * (184#64))) ∧
      u.readReg64 .x5 = word c.a.q.peer := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok9 := (h.frame).read (c.a.input) 8 (e.reads (c.a.input) (.inr fit9))
  have get9 : peek t.mem (c.a.input) = word c.a.q.peer := by
    rw [readView]
    exact val6
  have ok10 := (h.frame).read (c.a.state+1328) 8 (e.reads (c.a.state+1328) (.inr fit10))
  have get10 : peek t.mem (c.a.state+1328) = word c.a.q.peers := by
    rw [readView]
    exact val7
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in0 in1 ok9 get9 ok10 get10
  let path : List (Fin 206) := [9, 10, 11, 12, 13, 14, 15]
  have run : Located c.base t path ∧ trace c.base t path = (peerAddressEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10] using h.keep.1,?_,?_⟩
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
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerAddressEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in1,ok9,get9,ok10,get10]


theorem peerMask (e : Boundary c s)
    (h : At c s t (c.base+64))
    (in1 : t.readReg64 .x1 = c.a.input)
    (in4 : t.readReg64 .x4 = c.a.peer)
    (in5 : t.readReg64 .x5 = word c.a.q.peer)
    (fit16 : c.a.readWord (c.a.peer+72))
    (val13 : t.mem.read64 (c.a.peer+72) = c.a.q.capability) :
    ∃ u, Segment c.base t (peerMaskEvents c) u ∧ At c s u (c.base+72) ∧
      u.mem = t.mem ∧
      u.readReg64 .x1 = c.a.input ∧
      u.readReg64 .x4 = c.a.peer ∧
      u.readReg64 .x5 = word c.a.q.peer ∧
      u.readReg64 .x7 = (c.a.q.capability &&& 64) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok16 := (h.frame).read (c.a.peer+72) 8 (e.reads (c.a.peer+72) (.inr fit16))
  have get16 : peek t.mem (c.a.peer+72) = c.a.q.capability := by
    rw [readView]
    exact val13
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in1 in4 in5 ok16 get16
  let path : List (Fin 206) := [16, 17]
  have run : Located c.base t path ∧ trace c.base t path = (peerMaskEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16] using h.keep.1,?_,?_⟩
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
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      peerMaskEvents,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok16,get16]


theorem rememberPeer (e : Boundary c s)
    (h : At c s t (c.base+80))
    (in1 : t.readReg64 .x1 = c.a.input)
    (in4 : t.readReg64 .x4 = c.a.peer)
    (in5 : t.readReg64 .x5 = word c.a.q.peer)
    (fit20 : c.a.readWord (c.a.peer))
    (val16 : t.mem.read64 (c.a.peer) = c.a.q.generation)
    (fit24 : c.a.readWord (c.a.input+8))
    (val20 : t.mem.read64 (c.a.input+8) = word c.a.q.offset)
    (fit26 : c.a.readWord (c.a.input+16))
    (val22 : t.mem.read64 (c.a.input+16) = word c.a.q.bytes.length) :
    ∃ u, Segment c.base t (rememberPeerEvents c) u ∧ At c s u (c.base+112) ∧
      u.mem = (((t.mem.write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok20 := (h.frame).read (c.a.peer) 8 (e.reads (c.a.peer) (.inr fit20))
  have get20 : peek t.mem (c.a.peer) = c.a.q.generation := by
    rw [readView]
    exact val16
  have ok23 := (h.frame).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m23 := poke t.mem (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))
  have fr23 : Same c s m23 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image23 := loaded e fr23
  have ok24 := (fr23).read (c.a.input+8) 8 (e.reads (c.a.input+8) (.inr fit24))
  have get24 : peek m23 (c.a.input+8) = word c.a.q.offset := by
    rw [readView]
    simp only [m23,writeView]
    rw [Unchanged.whole (p:=c.a.input+8) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit24 hy)))]
    exact val20
  have ok25 := (fr23).write (c.frame+56) 8 (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m25 := poke m23 (c.frame+56) (word c.a.q.offset)
  have fr25 : Same c s m25 := Same.writeAt e fr23 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  have image25 := loaded e fr25
  have ok26 := (fr25).read (c.a.input+16) 8 (e.reads (c.a.input+16) (.inr fit26))
  have get26 : peek m25 (c.a.input+16) = word c.a.q.bytes.length := by
    rw [readView]
    simp only [m23,m25,writeView]
    rw [Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+56) (fun y hx hy => e.stackApart y (e.slot _ ⟨56,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit26 hy))), Unchanged.whole (p:=c.a.input+16) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry fit26 hy)))]
    exact val22
  have ok27 := (fr25).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m27 := poke m25 (c.frame+64) (word c.a.q.bytes.length)
  have fr27 : Same c s m27 := Same.writeAt e fr25 (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m23,m25,m27] at image align in1 in4 in5 ok20 get20 ok23 image23 ok24 get24 ok25 image25 ok26 get26 ok27
  let path : List (Fin 206) := [20, 21, 22, 23, 24, 25, 26, 27]
  have run : Located c.base t path ∧ trace c.base t path = (rememberPeerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27]
  let u := roll c.base t path
  have raw : u.mem = m27 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27]
  have mem : u.mem = (((t.mem.write64 (c.frame+48) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))).write64 (c.frame+56) (word c.a.q.offset)).write64 (c.frame+64) (word c.a.q.bytes.length)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (((c.a.q.generation <<< 32) ||| word c.a.q.peer))) 56 (by decide) (by decide) (by decide) (word c.a.q.offset)) 64 (by decide) (by decide) (by decide) (word c.a.q.bytes.length))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr27,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27] using h.keep.1,?_,?_⟩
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
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      rememberPeerEvents,m23,m25,m27,
      h.ipAt,h.stack,h.live,image,align,in1,in4,in5,ok20,get20,ok23,image23,ok24,get24,ok25,image25,ok26,get26,ok27]


end Libp2p.RpcPartial.ARM64
