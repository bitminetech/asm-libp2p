import Models.ConnTeardownARM64Events
import Proofs.ConnTeardownARM64Scratch
import Proofs.ConnTeardownARM64Facts

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem allocations (e : Boundary c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+92))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val21 : t.mem.read64 (c.a.stream r+312) = r.free.rpc.offset)
    (val23 : t.mem.read64 (c.a.stream r+288) = r.free.proposals.offset) :
    ∃ u, Segment c.base t (allocationsEvents c r) u ∧ At c s u (c.base+108) ∧
      u.mem = ((t.mem.write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok23 := (h.frame).read (c.a.stream r+312) 8 (e.reads (c.a.stream r+312) (.inr (.streamField r member 312 (by decide) (by decide))))
  have get23 : peek t.mem (c.a.stream r+312) = r.free.rpc.offset := by
    rw [readView]
    exact val21
  have ok24 := (h.frame).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m24 := poke t.mem (c.frame+72) (r.free.rpc.offset)
  have fr24 : Same c s m24 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image24 := loaded e fr24
  have ok25 := (fr24).read (c.a.stream r+288) 8 (e.reads (c.a.stream r+288) (.inr (.streamField r member 288 (by decide) (by decide))))
  have get25 : peek m24 (c.a.stream r+288) = r.free.proposals.offset := by
    rw [readView]
    simp only [m24,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 288 (by decide) (by decide)) hy)))]
    exact val23
  have ok26 := (fr24).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m26 := poke m24 (c.frame+80) (r.free.proposals.offset)
  have fr26 : Same c s m26 := Same.writeAt e fr24 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m24,m26] at image align in0 in3 in4 in5 ok23 get23 ok24 image24 ok25 get25 ok26
  let path : List (Fin 216) := [23, 24, 25, 26]
  have run : Located c.base t path ∧ trace c.base t path = (allocationsEvents c r) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26]
  let u := roll c.base t path
  have raw : u.mem = m26 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26]
  have mem : u.mem = ((t.mem.write64 (c.frame+72) (r.free.rpc.offset)).write64 (c.frame+80) (r.free.proposals.offset)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (r.free.rpc.offset)) 80 (by decide) (by decide) (by decide) (r.free.proposals.offset))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr26,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26] using h.keep.1,?_,?_⟩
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
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      allocationsEvents,m24,m26,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok23,get23,ok24,image24,ok25,get25,ok26]

theorem owner (e : Boundary c s) {r : StreamKill.Request}
    (h : At c s t (c.base+108))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = word r.free.streams) :
    ∃ u, Segment c.base t (ownerEvents c) u ∧ At c s u (c.base+124) ∧
      u.mem = ((t.mem.write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok27 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get27 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  have ok28 := (h.frame).write (c.frame+96) 8 (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m28 := poke t.mem (c.frame+96) (word (conn c.a.q))
  have fr28 : Same c s m28 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image28 := loaded e fr28
  have ok30 := (fr28).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m30 := poke m28 (c.frame+104) ((word (conn c.a.q) + 1520))
  have fr30 : Same c s m30 := Same.writeAt e fr28 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m28,m30] at image align in0 in3 in4 in5 ok27 get27 ok28 image28 ok30
  let path : List (Fin 216) := [27, 28, 29, 30]
  have run : Located c.base t path ∧ trace c.base t path = (ownerEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30]
  let u := roll c.base t path
  have raw : u.mem = m30 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30]
  have mem : u.mem = ((t.mem.write64 (c.frame+96) (word (conn c.a.q))).write64 (c.frame+104) ((word (conn c.a.q) + 1520))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (conn c.a.q))) 104 (by decide) (by decide) (by decide) ((word (conn c.a.q) + 1520)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr30,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30] using h.keep.1,?_,?_⟩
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
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ownerEvents,m28,m30,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok27,get27,ok28,image28,ok30]

theorem counts (e : Boundary c s) {r : StreamKill.Request}
    (h : At c s t (c.base+124))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val29 : t.mem.read64 (c.a.connection+1528) = r.free.live)
    (val31 : t.mem.read64 (c.a.connection+1544) = r.free.cursor) :
    ∃ u, Segment c.base t (countsEvents c) u ∧ At c s u (c.base+140) ∧
      u.mem = ((t.mem.write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok31 := (h.frame).read (c.a.connection+1528) 8 (e.reads (c.a.connection+1528) (.inr (.connField 1528 (by decide) (by decide))))
  have get31 : peek t.mem (c.a.connection+1528) = r.free.live := by
    rw [readView]
    exact val29
  have ok32 := (h.frame).write (c.frame+176) 8 (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m32 := poke t.mem (c.frame+176) (r.free.live)
  have fr32 : Same c s m32 := Same.writeAt e h.frame (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image32 := loaded e fr32
  have ok33 := (fr32).read (c.a.connection+1544) 8 (e.reads (c.a.connection+1544) (.inr (.connField 1544 (by decide) (by decide))))
  have get33 : peek m32 (c.a.connection+1544) = r.free.cursor := by
    rw [readView]
    simp only [m32,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.connField 1544 (by decide) (by decide)) hy)))]
    exact val31
  have ok34 := (fr32).write (c.frame+184) 8 (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m34 := poke m32 (c.frame+184) (r.free.cursor)
  have fr34 : Same c s m34 := Same.writeAt e fr32 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m32,m34] at image align in0 in3 in4 in5 ok31 get31 ok32 image32 ok33 get33 ok34
  let path : List (Fin 216) := [31, 32, 33, 34]
  have run : Located c.base t path ∧ trace c.base t path = (countsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34]
  let u := roll c.base t path
  have raw : u.mem = m34 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34]
  have mem : u.mem = ((t.mem.write64 (c.frame+176) (r.free.live)).write64 (c.frame+184) (r.free.cursor)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 176 (by decide) (by decide) (by decide) (r.free.live)) 184 (by decide) (by decide) (by decide) (r.free.cursor))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr34,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34] using h.keep.1,?_,?_⟩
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
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      countsEvents,m32,m34,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok31,get31,ok32,image32,ok33,get33,ok34]

theorem metadata (e : Boundary c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+140))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val33 : t.mem.read64 (c.a.connection+1464) = r.free.current)
    (val35 : t.mem.read64 (c.a.stream r+24) = r.reset.flags) :
    ∃ u, Segment c.base t (metadataEvents c r) u ∧ At c s u (c.base+156) ∧
      u.mem = ((t.mem.write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok35 := (h.frame).read (c.a.connection+1464) 8 (e.reads (c.a.connection+1464) (.inr (.connField 1464 (by decide) (by decide))))
  have get35 : peek t.mem (c.a.connection+1464) = r.free.current := by
    rw [readView]
    exact val33
  have ok36 := (h.frame).write (c.frame+192) 8 (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m36 := poke t.mem (c.frame+192) (r.free.current)
  have fr36 : Same c s m36 := Same.writeAt e h.frame (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  have image36 := loaded e fr36
  have ok37 := (fr36).read (c.a.stream r+24) 8 (e.reads (c.a.stream r+24) (.inr (.streamField r member 24 (by decide) (by decide))))
  have get37 : peek m36 (c.a.stream r+24) = r.reset.flags := by
    rw [readView]
    simp only [m36,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+24) (keepStore _ _ (p:=c.frame+192) (fun y hx hy => e.stackApart y (e.slot _ ⟨192,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 24 (by decide) (by decide)) hy)))]
    exact val35
  have ok38 := (fr36).write (c.frame+128) 8 (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m38 := poke m36 (c.frame+128) (r.reset.flags)
  have fr38 : Same c s m38 := Same.writeAt e fr36 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m36,m38] at image align in0 in3 in4 in5 ok35 get35 ok36 image36 ok37 get37 ok38
  let path : List (Fin 216) := [35, 36, 37, 38]
  have run : Located c.base t path ∧ trace c.base t path = (metadataEvents c r) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38]
  let u := roll c.base t path
  have raw : u.mem = m38 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38]
  have mem : u.mem = ((t.mem.write64 (c.frame+192) (r.free.current)).write64 (c.frame+128) (r.reset.flags)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (r.free.current)) 128 (by decide) (by decide) (by decide) (r.reset.flags))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr38,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38] using h.keep.1,?_,?_⟩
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
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      metadataEvents,m36,m38,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok35,get35,ok36,image36,ok37,get37,ok38]

theorem queue (e : Boundary c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+156))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val37 : t.mem.read64 (c.a.stream r+96) = r.free.tail)
    (val39 : t.mem.read64 (c.a.stream r+104) = r.free.bytes) :
    ∃ u, Segment c.base t (queueEvents c r) u ∧ At c s u (c.base+172) ∧
      u.mem = ((t.mem.write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok39 := (h.frame).read (c.a.stream r+96) 8 (e.reads (c.a.stream r+96) (.inr (.streamField r member 96 (by decide) (by decide))))
  have get39 : peek t.mem (c.a.stream r+96) = r.free.tail := by
    rw [readView]
    exact val37
  have ok40 := (h.frame).write (c.frame+136) 8 (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m40 := poke t.mem (c.frame+136) (r.free.tail)
  have fr40 : Same c s m40 := Same.writeAt e h.frame (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image40 := loaded e fr40
  have ok41 := (fr40).read (c.a.stream r+104) 8 (e.reads (c.a.stream r+104) (.inr (.streamField r member 104 (by decide) (by decide))))
  have get41 : peek m40 (c.a.stream r+104) = r.free.bytes := by
    rw [readView]
    simp only [m40,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 104 (by decide) (by decide)) hy)))]
    exact val39
  have ok42 := (fr40).write (c.frame+144) 8 (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m42 := poke m40 (c.frame+144) (r.free.bytes)
  have fr42 : Same c s m42 := Same.writeAt e fr40 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m40,m42] at image align in0 in3 in4 in5 ok39 get39 ok40 image40 ok41 get41 ok42
  let path : List (Fin 216) := [39, 40, 41, 42]
  have run : Located c.base t path ∧ trace c.base t path = (queueEvents c r) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42]
  let u := roll c.base t path
  have raw : u.mem = m42 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42]
  have mem : u.mem = ((t.mem.write64 (c.frame+136) (r.free.tail)).write64 (c.frame+144) (r.free.bytes)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 136 (by decide) (by decide) (by decide) (r.free.tail)) 144 (by decide) (by decide) (by decide) (r.free.bytes))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr42,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42] using h.keep.1,?_,?_⟩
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
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      queueEvents,m40,m42,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok39,get39,ok40,image40,ok41,get41,ok42]


end Libp2p.ConnTeardown.ARM64
