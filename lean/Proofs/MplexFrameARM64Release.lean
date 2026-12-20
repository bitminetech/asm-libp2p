import Models.MplexFrameARM64Events
import Proofs.MplexFrameARM64Scratch

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem selectStream (e : Boundary c s)
    (h : At c s t (c.base+396))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = x)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (val90 : t.mem.read64 (c.frame+88) = lookup c.a.q)
    (val93 : t.mem.read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base t (selectStreamEvents c) u ∧ At c s u (c.base+424) ∧
      u.mem = (((t.mem.write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = x ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = c.a.row := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok99 := (h.frame).read (c.frame+88) 8 (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get99 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val90
  have ok100 := (h.frame).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m100 := poke t.mem (c.frame+64) (lookup c.a.q)
  have fr100 : Same c s m100 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image100 := loaded e fr100
  have ok102 := (fr100).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get102 : peek m100 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m100,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val93
  have ok103 := (fr100).write (c.frame+240) 8 (e.writes (c.frame+240) (.inl ⟨240,by decide,by decide,by decide,rfl⟩))
  let m103 := poke m100 (c.frame+240) (word (offset c.a.q))
  have fr103 : Same c s m103 := Same.writeAt e fr100 (.inl ⟨240,by decide,by decide,by decide,rfl⟩) _
  have image103 := loaded e fr103
  have ok105 := (fr103).write (c.frame+248) 8 (e.writes (c.frame+248) (.inl ⟨248,by decide,by decide,by decide,rfl⟩))
  let m105 := poke m103 (c.frame+248) ((1#64))
  have fr105 : Same c s m105 := Same.writeAt e fr103 (.inl ⟨248,by decide,by decide,by decide,rfl⟩) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m100,m103,m105] at image align in0 in3 in4 ok99 get99 ok100 image100 ok102 get102 ok103 image103 ok105
  let path : List (Fin 195) := [99, 100, 101, 102, 103, 104, 105]
  have run : Located c.base t path ∧ trace c.base t path = (selectStreamEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105]
  let u := roll c.base t path
  have raw : u.mem = m105 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105]
  have mem : u.mem = (((t.mem.write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr105,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105] using h.keep.1,?_,?_⟩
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
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m100,m103,m105,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok99,get99,ok100,image100,ok102,get102,ok103,image103,ok105]


theorem setHandle (e : Boundary c s)
    (h : At c s t (c.base+424))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = x)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = c.a.row)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val97 : t.mem.read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val103 : t.mem.read64 (c.a.connection+1480) = v) :
    ∃ u, Segment c.base t (setHandleEvents c) u ∧ At c s u (c.base+452) ∧
      u.mem = ((t.mem.write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = x ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = c.a.row ∧
      u.readReg64 .x6 = v := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok106 := (h.frame).read (c.a.row) 8 (e.reads (c.a.row) (.inr (.stateWord fit0)))
  have get106 : peek t.mem (c.a.row) = y := by
    rw [readView]
    exact val97
  have ok109 := (h.frame).write (c.frame+224) 8 (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m109 := poke t.mem (c.frame+224) (((y <<< 32) ||| x))
  have fr109 : Same c s m109 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image109 := loaded e fr109
  have ok111 := (fr109).write (c.frame+232) 8 (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m111 := poke m109 (c.frame+232) ((7#64))
  have fr111 : Same c s m111 := Same.writeAt e fr109 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  have image111 := loaded e fr111
  have ok112 := (fr111).read (c.a.connection+1480) 8 (e.reads (c.a.connection+1480) (.inr (.stateWord fit1480)))
  have get112 : peek m111 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m109,m111,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val103
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m109,m111] at image align in0 in3 in4 in5 ok106 get106 ok109 image109 ok111 image111 ok112 get112
  let path : List (Fin 195) := [106, 107, 108, 109, 110, 111, 112]
  have run : Located c.base t path ∧ trace c.base t path = (setHandleEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112]
  let u := roll c.base t path
  have raw : u.mem = m111 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112]
  have mem : u.mem = ((t.mem.write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr111,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112] using h.keep.1,?_,?_⟩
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
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m109,m111,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok106,get106,ok109,image109,ok111,image111,ok112,get112]


theorem setRelease (e : Boundary c s)
    (h : At c s t (c.base+460))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = v)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = c.a.row)
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val107 : t.mem.read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val109 : t.mem.read64 (c.a.row+288) = y) :
    ∃ u, Segment c.base t (setReleaseEvents c) u ∧ At c s u (c.base+484) ∧
      u.mem = (((t.mem.write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x4 = c.a.connection := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok115 := (h.frame).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m115 := poke t.mem (c.frame+88) (v)
  have fr115 : Same c s m115 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image115 := loaded e fr115
  have ok117 := (fr115).read (c.a.row+312) 8 (e.reads (c.a.row+312) (.inr (.stateWord fit312)))
  have get117 : peek m115 (c.a.row+312) = x := by
    rw [readView]
    simp only [m115,writeView]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val107
  have ok118 := (fr115).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m118 := poke m115 (c.frame+72) (x)
  have fr118 : Same c s m118 := Same.writeAt e fr115 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image118 := loaded e fr118
  have ok119 := (fr118).read (c.a.row+288) 8 (e.reads (c.a.row+288) (.inr (.stateWord fit288)))
  have get119 : peek m118 (c.a.row+288) = y := by
    rw [readView]
    simp only [m115,m118,writeView]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val109
  have ok120 := (fr118).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m120 := poke m118 (c.frame+80) (y)
  have fr120 : Same c s m120 := Same.writeAt e fr118 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m115,m118,m120] at image align in0 in3 in4 in5 ok115 image115 ok117 get117 ok118 image118 ok119 get119 ok120
  let path : List (Fin 195) := [115, 116, 117, 118, 119, 120]
  have run : Located c.base t path ∧ trace c.base t path = (setReleaseEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120]
  let u := roll c.base t path
  have raw : u.mem = m120 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120]
  have mem : u.mem = (((t.mem.write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr120,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120] using h.keep.1,?_,?_⟩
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
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m115,m118,m120,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok115,image115,ok117,get117,ok118,image118,ok119,get119,ok120]


theorem copyConn (e : Boundary c s)
    (h : At c s t (c.base+484))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (val111 : t.mem.read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val115 : t.mem.read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val117 : t.mem.read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment c.base t (copyConnEvents c) u ∧ At c s u (c.base+516) ∧
      u.mem = ((((t.mem.write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok121 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get121 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val111
  have ok122 := (h.frame).write (c.frame+96) 8 (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m122 := poke t.mem (c.frame+96) (word (offset c.a.q))
  have fr122 : Same c s m122 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image122 := loaded e fr122
  have ok124 := (fr122).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m124 := poke m122 (c.frame+104) ((word (offset c.a.q) + 1520))
  have fr124 : Same c s m124 := Same.writeAt e fr122 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image124 := loaded e fr124
  have ok125 := (fr124).read (c.a.connection+1528) 8 (e.reads (c.a.connection+1528) (.inr (.stateWord fit1528)))
  have get125 : peek m124 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m122,m124,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val115
  have ok126 := (fr124).write (c.frame+176) 8 (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m126 := poke m124 (c.frame+176) (c.a.q.finish.kill.free.live)
  have fr126 : Same c s m126 := Same.writeAt e fr124 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image126 := loaded e fr126
  have ok127 := (fr126).read (c.a.connection+1544) 8 (e.reads (c.a.connection+1544) (.inr (.stateWord fit1544)))
  have get127 : peek m126 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m122,m124,m126,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val117
  have ok128 := (fr126).write (c.frame+184) 8 (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m128 := poke m126 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  have fr128 : Same c s m128 := Same.writeAt e fr126 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m122,m124,m126,m128] at image align in0 in3 in4 ok121 get121 ok122 image122 ok124 image124 ok125 get125 ok126 image126 ok127 get127 ok128
  let path : List (Fin 195) := [121, 122, 123, 124, 125, 126, 127, 128]
  have run : Located c.base t path ∧ trace c.base t path = (copyConnEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128]
  let u := roll c.base t path
  have raw : u.mem = m128 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128]
  have mem : u.mem = ((((t.mem.write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr128,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128] using h.keep.1,?_,?_⟩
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
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m122,m124,m126,m128,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok121,get121,ok122,image122,ok124,image124,ok125,get125,ok126,image126,ok127,get127,ok128]


end Libp2p.MplexFrame.ARM64
