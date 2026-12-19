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

theorem generation (e : Boundary c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+172))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val41 : t.mem.read64 (c.a.stream r) = x)
    (val43 : t.mem.read64 (c.frame+88) = y) :
    ∃ u, Segment c.base t (generationEvents c r) u ∧ At c s u (c.base+188) ∧
      u.mem = t.mem ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x5 = word r.free.streams ∧
      u.readReg64 .x6 = (x <<< 32) ∧
      u.readReg64 .x7 = (y ||| (x <<< 32)) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok43 := (h.frame).read (c.a.stream r) 8 (e.reads (c.a.stream r) (.inr (by simpa [word] using (Args.readWord.streamField r member 0 (by decide) (by decide)))))
  have get43 : peek t.mem (c.a.stream r) = x := by
    rw [readView]
    exact val41
  have ok45 := (h.frame).read (c.frame+88) 8 (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get45 : peek t.mem (c.frame+88) = y := by
    rw [readView]
    exact val43
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align in0 in3 in5 ok43 get43 ok45 get45
  let path : List (Fin 216) := [43, 44, 45, 46]
  have run : Located c.base t path ∧ trace c.base t path = (generationEvents c r) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45] using h.keep.1,?_,?_⟩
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
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      generationEvents,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok43,get43,ok45,get45]

theorem stamp (e : Boundary c s) {r : StreamKill.Request}
    (h : At c s t (c.base+188))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (in6 : t.readReg64 .x6 = x)
    (in7 : t.readReg64 .x7 = y) :
    ∃ u, Segment c.base t (stampEvents c) u ∧ At c s u (c.base+208) ∧
      u.mem = (((t.mem.write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x5 = word r.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok47 := (h.frame).write (c.frame+224) 8 (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m47 := poke t.mem (c.frame+224) (y)
  have fr47 : Same c s m47 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image47 := loaded e fr47
  have ok49 := (fr47).write (c.frame+152) 8 (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m49 := poke m47 (c.frame+152) ((x >>> 32))
  have fr49 : Same c s m49 := Same.writeAt e fr47 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image49 := loaded e fr49
  have ok51 := (fr49).write (c.frame+232) 8 (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m51 := poke m49 (c.frame+232) ((7#64))
  have fr51 : Same c s m51 := Same.writeAt e fr49 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m47,m49,m51] at image align in0 in3 in5 in6 in7 ok47 image47 ok49 image49 ok51
  let path : List (Fin 216) := [47, 48, 49, 50, 51]
  have run : Located c.base t path ∧ trace c.base t path = (stampEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51]
  let u := roll c.base t path
  have raw : u.mem = m51 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51]
  have mem : u.mem = (((t.mem.write64 (c.frame+224) (y)).write64 (c.frame+152) ((x >>> 32))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (y)) 152 (by decide) (by decide) (by decide) ((x >>> 32))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr51,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51] using h.keep.1,?_,?_⟩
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
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      stampEvents,m47,m49,m51,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in6,in7,ok47,image47,ok49,image49,ok51]

theorem links (e : Boundary c s) {r : StreamKill.Request} (member : Member c.a.q r)
    (h : At c s t (c.base+208))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.stream r)
    (in5 : t.readReg64 .x5 = word r.free.streams)
    (val52 : t.mem.read64 (c.a.stream r+112) = r.free.next) :
    ∃ u, Segment c.base t (linksEvents c r) u ∧ At c s u (c.base+232) ∧
      u.mem = (((t.mem.write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.stream r ∧
      u.readReg64 .x5 = word r.free.streams ∧
      u.readReg64 .x7 = r.free.next := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok53 := (h.frame).write (c.frame+168) 8 (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m53 := poke t.mem (c.frame+168) ((-1#64))
  have fr53 : Same c s m53 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image53 := loaded e fr53
  have ok54 := (fr53).read (c.a.stream r+112) 8 (e.reads (c.a.stream r+112) (.inr (.streamField r member 112 (by decide) (by decide))))
  have get54 : peek m53 (c.a.stream r+112) = r.free.next := by
    rw [readView]
    simp only [m53,writeView]
    rw [Unchanged.whole (p:=c.a.stream r+112) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.streamField r member 112 (by decide) (by decide)) hy)))]
    exact val52
  have ok55 := (fr53).write (c.frame+160) 8 (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m55 := poke m53 (c.frame+160) (r.free.next)
  have fr55 : Same c s m55 := Same.writeAt e fr53 (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image55 := loaded e fr55
  have ok57 := (fr55).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m57 := poke m55 (c.frame+112) ((0#64))
  have fr57 : Same c s m57 := Same.writeAt e fr55 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m53,m55,m57] at image align in0 in3 in5 ok53 image53 ok54 get54 ok55 image55 ok57
  let path : List (Fin 216) := [52, 53, 54, 55, 56, 57]
  have run : Located c.base t path ∧ trace c.base t path = (linksEvents c r) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57]
  let u := roll c.base t path
  have raw : u.mem = m57 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57]
  have mem : u.mem = (((t.mem.write64 (c.frame+168) ((-1#64))).write64 (c.frame+160) (r.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) ((-1#64))) 160 (by decide) (by decide) (by decide) (r.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr57,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57] using h.keep.1,?_,?_⟩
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
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linksEvents,m53,m55,m57,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok53,image53,ok54,get54,ok55,image55,ok57]


end Libp2p.ConnTeardown.ARM64
