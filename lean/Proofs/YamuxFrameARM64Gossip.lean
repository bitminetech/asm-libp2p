import Models.YamuxFrameARM64Events
import Proofs.YamuxFrameARM64Scratch

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getKind (e : Boundary c s)
    (h : At c s t (c.base+724))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit32 : ∀ y, covers (c.a.row+32) 8 y → covers c.a.state c.a.extent y)
    (val174 : t.mem.read64 (c.a.row+32) = c.a.q.finish.kill.free.kind) :
    ∃ u, Segment c.base t (getKindEvents c) u ∧ At c s u (c.base+740) ∧
      u.mem = (t.mem.write64 (c.frame+120) ((0#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x6 = (c.a.q.finish.kill.free.kind - 1) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok182 := (h.frame).write (c.frame+120) 8 (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m182 := poke t.mem (c.frame+120) ((0#64))
  have fr182 : Same c s m182 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image182 := loaded e fr182
  have ok183 := (fr182).read (c.a.row+32) 8 (e.reads (c.a.row+32) (.inr (.stateWord fit32)))
  have get183 : peek m182 (c.a.row+32) = c.a.q.finish.kill.free.kind := by
    rw [readView]
    simp only [m182,writeView]
    rw [Unchanged.whole (p:=c.a.row+32) (keepStore _ _ (p:=c.frame+120) (fun y hx hy => e.stackApart y (e.slot _ ⟨120,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit32) hy)))]
    exact val174
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m182] at image align in0 in3 ok182 image182 ok183 get183
  let path : List (Fin 263) := [181, 182, 183, 184]
  have run : Located c.base t path ∧ trace c.base t path = (getKindEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183]
  let u := roll c.base t path
  have raw : u.mem = m182 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183]
  have mem : u.mem = (t.mem.write64 (c.frame+120) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr182,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183] using h.keep.1,?_,?_⟩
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
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getKindEvents,m182,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok182,image182,ok183,get183]


theorem getPeer (e : Boundary c s)
    (h : At c s t (c.base+748))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit56 : ∀ y, covers (c.a.row+56) 8 y → covers c.a.state c.a.extent y)
    (val177 : t.mem.read64 (c.a.row+56) = c.a.q.finish.kill.free.peer) :
    ∃ u, Segment c.base t (getPeerEvents c) u ∧ At c s u (c.base+752) ∧
      u.mem = t.mem ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x6 = c.a.q.finish.kill.free.peer := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok187 := (h.frame).read (c.a.row+56) 8 (e.reads (c.a.row+56) (.inr (.stateWord fit56)))
  have get187 : peek t.mem (c.a.row+56) = c.a.q.finish.kill.free.peer := by
    rw [readView]
    exact val177
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in0 in3 ok187 get187
  let path : List (Fin 263) := [187]
  have run : Located c.base t path ∧ trace c.base t path = (getPeerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187] using h.keep.1,?_,?_⟩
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
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      getPeerEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok187,get187]


theorem locatePeer (e : Boundary c s)
    (h : At c s t (c.base+760))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in6 : t.readReg64 .x6 = c.a.q.finish.kill.free.peer)
    (fit1328 : ∀ y, covers (c.a.state+1328) 8 y → covers c.a.state c.a.extent y)
    (val181 : t.mem.read64 (c.a.state+1328) = word c.a.q.finish.kill.free.peers) :
    ∃ u, Segment c.base t (locatePeerEvents c) u ∧ At c s u (c.base+784) ∧
      u.mem = (t.mem.write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x6 = c.a.gossip := by
  have addr : (c.a.q.finish.kill.free.peer * 184 + word c.a.q.finish.kill.free.peers) + c.a.state = c.a.gossip := BitVec.add_comm _ _
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok192 := (h.frame).read (c.a.state+1328) 8 (e.reads (c.a.state+1328) (.inr (.stateWord fit1328)))
  have get192 : peek t.mem (c.a.state+1328) = word c.a.q.finish.kill.free.peers := by
    rw [readView]
    exact val181
  have ok194 := (h.frame).write (c.frame+120) 8 (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m194 := poke t.mem (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))
  have fr194 : Same c s m194 := Same.writeAt e h.frame (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image194 := loaded e fr194
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m194] at image align in0 in6 ok192 get192 ok194 image194
  let path : List (Fin 263) := [190, 191, 192, 193, 194, 195]
  have run : Located c.base t path ∧ trace c.base t path = (locatePeerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194]
  let u := roll c.base t path
  have raw : u.mem = m194 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194]
  have mem : u.mem = (t.mem.write64 (c.frame+120) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 120 (by decide) (by decide) (by decide) (((c.a.q.finish.kill.free.peer * (184#64)) + word c.a.q.finish.kill.free.peers)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr194,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194] using h.keep.1,?_,?_⟩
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
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      locatePeerEvents,m194,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok192,get192,ok194,image194]


theorem copyPeer (e : Boundary c s)
    (h : At c s t (c.base+784))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in6 : t.readReg64 .x6 = c.a.gossip)
    (fit80 : ∀ y, covers (c.a.gossip+80) 8 y → covers c.a.state c.a.extent y)
    (val185 : t.mem.read64 (c.a.gossip+80) = c.a.q.finish.kill.free.outbound)
    (fit88 : ∀ y, covers (c.a.gossip+88) 8 y → covers c.a.state c.a.extent y)
    (val187 : t.mem.read64 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound)
    (fit72 : ∀ y, covers (c.a.gossip+72) 8 y → covers c.a.state c.a.extent y)
    (val189 : t.mem.read64 (c.a.gossip+72) = c.a.q.finish.kill.free.flags) :
    ∃ u, Segment c.base t (copyPeerEvents c) u ∧ At c s u (c.base+808) ∧
      u.mem = (((t.mem.write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) ∧
      u.readReg64 .x0 = c.a.state := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok196 := (h.frame).read (c.a.gossip+80) 8 (e.reads (c.a.gossip+80) (.inr (.stateWord fit80)))
  have get196 : peek t.mem (c.a.gossip+80) = c.a.q.finish.kill.free.outbound := by
    rw [readView]
    exact val185
  have ok197 := (h.frame).write (c.frame+200) 8 (e.writes (c.frame+200) (.inl ⟨200,by decide,by decide,by decide,rfl⟩))
  let m197 := poke t.mem (c.frame+200) (c.a.q.finish.kill.free.outbound)
  have fr197 : Same c s m197 := Same.writeAt e h.frame (.inl ⟨200,by decide,by decide,by decide,rfl⟩) _
  have image197 := loaded e fr197
  have ok198 := (fr197).read (c.a.gossip+88) 8 (e.reads (c.a.gossip+88) (.inr (.stateWord fit88)))
  have get198 : peek m197 (c.a.gossip+88) = c.a.q.finish.kill.free.inbound := by
    rw [readView]
    simp only [m197,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+88) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit88) hy)))]
    exact val187
  have ok199 := (fr197).write (c.frame+208) 8 (e.writes (c.frame+208) (.inl ⟨208,by decide,by decide,by decide,rfl⟩))
  let m199 := poke m197 (c.frame+208) (c.a.q.finish.kill.free.inbound)
  have fr199 : Same c s m199 := Same.writeAt e fr197 (.inl ⟨208,by decide,by decide,by decide,rfl⟩) _
  have image199 := loaded e fr199
  have ok200 := (fr199).read (c.a.gossip+72) 8 (e.reads (c.a.gossip+72) (.inr (.stateWord fit72)))
  have get200 : peek m199 (c.a.gossip+72) = c.a.q.finish.kill.free.flags := by
    rw [readView]
    simp only [m197,m199,writeView]
    rw [Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+208) (fun y hx hy => e.stackApart y (e.slot _ ⟨208,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy))), Unchanged.whole (p:=c.a.gossip+72) (keepStore _ _ (p:=c.frame+200) (fun y hx hy => e.stackApart y (e.slot _ ⟨200,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit72) hy)))]
    exact val189
  have ok201 := (fr199).write (c.frame+216) 8 (e.writes (c.frame+216) (.inl ⟨216,by decide,by decide,by decide,rfl⟩))
  let m201 := poke m199 (c.frame+216) (c.a.q.finish.kill.free.flags)
  have fr201 : Same c s m201 := Same.writeAt e fr199 (.inl ⟨216,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m197,m199,m201] at image align in0 in6 ok196 get196 ok197 image197 ok198 get198 ok199 image199 ok200 get200 ok201
  let path : List (Fin 263) := [196, 197, 198, 199, 200, 201]
  have run : Located c.base t path ∧ trace c.base t path = (copyPeerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201]
  let u := roll c.base t path
  have raw : u.mem = m201 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201]
  have mem : u.mem = (((t.mem.write64 (c.frame+200) (c.a.q.finish.kill.free.outbound)).write64 (c.frame+208) (c.a.q.finish.kill.free.inbound)).write64 (c.frame+216) (c.a.q.finish.kill.free.flags)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 200 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.outbound)) 208 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.inbound)) 216 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.flags))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr201,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201] using h.keep.1,?_,?_⟩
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
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyPeerEvents,m197,m199,m201,
      h.ipAt,h.stack,h.live,image,align,in0,in6,ok196,get196,ok197,image197,ok198,get198,ok199,image199,ok200,get200,ok201]


end Libp2p.YamuxFrame.ARM64
