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


theorem selectStream (e : Boundary c s)
    (h : At c s t (c.base+468))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = x)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (val109 : t.mem.read64 (c.frame+88) = lookup c.a.q)
    (val112 : t.mem.read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment c.base t (selectStreamEvents c) u ∧ At c s u (c.base+496) ∧
      u.mem = (((t.mem.write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = x ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = c.a.row := by
  have addr : lookup c.a.q + c.a.state = c.a.row := BitVec.add_comm _ _
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok117 := (h.frame).read (c.frame+88) 8 (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get117 : peek t.mem (c.frame+88) = lookup c.a.q := by
    rw [readView]
    exact val109
  have ok118 := (h.frame).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m118 := poke t.mem (c.frame+64) (lookup c.a.q)
  have fr118 : Same c s m118 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image118 := loaded e fr118
  have ok120 := (fr118).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get120 : peek m118 (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    simp only [m118,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+48) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨48,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val112
  have ok121 := (fr118).write (c.frame+240) 8 (e.writes (c.frame+240) (.inl ⟨240,by decide,by decide,by decide,rfl⟩))
  let m121 := poke m118 (c.frame+240) (word (offset c.a.q))
  have fr121 : Same c s m121 := Same.writeAt e fr118 (.inl ⟨240,by decide,by decide,by decide,rfl⟩) _
  have image121 := loaded e fr121
  have ok123 := (fr121).write (c.frame+248) 8 (e.writes (c.frame+248) (.inl ⟨248,by decide,by decide,by decide,rfl⟩))
  let m123 := poke m121 (c.frame+248) ((1#64))
  have fr123 : Same c s m123 := Same.writeAt e fr121 (.inl ⟨248,by decide,by decide,by decide,rfl⟩) _
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m118,m121,m123] at image align in0 in3 in4 ok117 get117 ok118 image118 ok120 get120 ok121 image121 ok123
  let path : List (Fin 263) := [117, 118, 119, 120, 121, 122, 123]
  have run : Located c.base t path ∧ trace c.base t path = (selectStreamEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123]
  let u := roll c.base t path
  have raw : u.mem = m123 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123]
  have mem : u.mem = (((t.mem.write64 (c.frame+64) (lookup c.a.q)).write64 (c.frame+240) (word (offset c.a.q))).write64 (c.frame+248) ((1#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (lookup c.a.q)) 240 (by decide) (by decide) (by decide) (word (offset c.a.q))) 248 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr123,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123] using h.keep.1,?_,?_⟩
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
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      selectStreamEvents,m118,m121,m123,addr,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok117,get117,ok118,image118,ok120,get120,ok121,image121,ok123]


theorem setHandle (e : Boundary c s)
    (h : At c s t (c.base+496))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = x)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = c.a.row)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val116 : t.mem.read64 (c.a.row) = y)
    (fit1480 : ∀ y, covers (c.a.connection+1480) 8 y → covers c.a.state c.a.extent y)
    (val122 : t.mem.read64 (c.a.connection+1480) = v) :
    ∃ u, Segment c.base t (setHandleEvents c) u ∧ At c s u (c.base+528) ∧
      u.mem = ((t.mem.write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = x ∧
      u.readReg64 .x4 = c.a.connection ∧
      u.readReg64 .x5 = c.a.row ∧
      u.readReg64 .x6 = (v &&& 8) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok124 := (h.frame).read (c.a.row) 8 (e.reads (c.a.row) (.inr (.stateWord fit0)))
  have get124 : peek t.mem (c.a.row) = y := by
    rw [readView]
    exact val116
  have ok127 := (h.frame).write (c.frame+224) 8 (e.writes (c.frame+224) (.inl ⟨224,by decide,by decide,by decide,rfl⟩))
  let m127 := poke t.mem (c.frame+224) (((y <<< 32) ||| x))
  have fr127 : Same c s m127 := Same.writeAt e h.frame (.inl ⟨224,by decide,by decide,by decide,rfl⟩) _
  have image127 := loaded e fr127
  have ok129 := (fr127).write (c.frame+232) 8 (e.writes (c.frame+232) (.inl ⟨232,by decide,by decide,by decide,rfl⟩))
  let m129 := poke m127 (c.frame+232) ((7#64))
  have fr129 : Same c s m129 := Same.writeAt e fr127 (.inl ⟨232,by decide,by decide,by decide,rfl⟩) _
  have image129 := loaded e fr129
  have ok130 := (fr129).read (c.a.connection+1480) 8 (e.reads (c.a.connection+1480) (.inr (.stateWord fit1480)))
  have get130 : peek m129 (c.a.connection+1480) = v := by
    rw [readView]
    simp only [m127,m129,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+232) (fun y hx hy => e.stackApart y (e.slot _ ⟨232,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy))), Unchanged.whole (p:=c.a.connection+1480) (keepStore _ _ (p:=c.frame+224) (fun y hx hy => e.stackApart y (e.slot _ ⟨224,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1480) hy)))]
    exact val122
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m127,m129] at image align in0 in3 in4 in5 ok124 get124 ok127 image127 ok129 image129 ok130 get130
  let path : List (Fin 263) := [124, 125, 126, 127, 128, 129, 130, 131]
  have run : Located c.base t path ∧ trace c.base t path = (setHandleEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130]
  let u := roll c.base t path
  have raw : u.mem = m129 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130]
  have mem : u.mem = ((t.mem.write64 (c.frame+224) (((y <<< 32) ||| x))).write64 (c.frame+232) ((7#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 224 (by decide) (by decide) (by decide) (((y <<< 32) ||| x))) 232 (by decide) (by decide) (by decide) ((7#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr129,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130] using h.keep.1,?_,?_⟩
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
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setHandleEvents,m127,m129,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok124,get124,ok127,image127,ok129,image129,ok130,get130]


theorem setRelease (e : Boundary c s)
    (h : At c s t (c.base+536))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = v)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (in5 : t.readReg64 .x5 = c.a.row)
    (fit312 : ∀ y, covers (c.a.row+312) 8 y → covers c.a.state c.a.extent y)
    (val127 : t.mem.read64 (c.a.row+312) = x)
    (fit288 : ∀ y, covers (c.a.row+288) 8 y → covers c.a.state c.a.extent y)
    (val129 : t.mem.read64 (c.a.row+288) = y) :
    ∃ u, Segment c.base t (setReleaseEvents c) u ∧ At c s u (c.base+560) ∧
      u.mem = (((t.mem.write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x4 = c.a.connection := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok134 := (h.frame).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m134 := poke t.mem (c.frame+88) (v)
  have fr134 : Same c s m134 := Same.writeAt e h.frame (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image134 := loaded e fr134
  have ok136 := (fr134).read (c.a.row+312) 8 (e.reads (c.a.row+312) (.inr (.stateWord fit312)))
  have get136 : peek m134 (c.a.row+312) = x := by
    rw [readView]
    simp only [m134,writeView]
    rw [Unchanged.whole (p:=c.a.row+312) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit312) hy)))]
    exact val127
  have ok137 := (fr134).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m137 := poke m134 (c.frame+72) (x)
  have fr137 : Same c s m137 := Same.writeAt e fr134 (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image137 := loaded e fr137
  have ok138 := (fr137).read (c.a.row+288) 8 (e.reads (c.a.row+288) (.inr (.stateWord fit288)))
  have get138 : peek m137 (c.a.row+288) = y := by
    rw [readView]
    simp only [m134,m137,writeView]
    rw [Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+72) (fun y hx hy => e.stackApart y (e.slot _ ⟨72,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy))), Unchanged.whole (p:=c.a.row+288) (keepStore _ _ (p:=c.frame+88) (fun y hx hy => e.stackApart y (e.slot _ ⟨88,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit288) hy)))]
    exact val129
  have ok139 := (fr137).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m139 := poke m137 (c.frame+80) (y)
  have fr139 : Same c s m139 := Same.writeAt e fr137 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m134,m137,m139] at image align in0 in3 in4 in5 ok134 image134 ok136 get136 ok137 image137 ok138 get138 ok139
  let path : List (Fin 263) := [134, 135, 136, 137, 138, 139]
  have run : Located c.base t path ∧ trace c.base t path = (setReleaseEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139]
  let u := roll c.base t path
  have raw : u.mem = m139 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139]
  have mem : u.mem = (((t.mem.write64 (c.frame+88) (v)).write64 (c.frame+72) (x)).write64 (c.frame+80) (y)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 88 (by decide) (by decide) (by decide) (v)) 72 (by decide) (by decide) (by decide) (x)) 80 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr139,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139] using h.keep.1,?_,?_⟩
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
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      setReleaseEvents,m134,m137,m139,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,in5,ok134,image134,ok136,get136,ok137,image137,ok138,get138,ok139]


theorem copyConn (e : Boundary c s)
    (h : At c s t (c.base+560))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in4 : t.readReg64 .x4 = c.a.connection)
    (val131 : t.mem.read64 (c.frame+48) = word (offset c.a.q))
    (fit1528 : ∀ y, covers (c.a.connection+1528) 8 y → covers c.a.state c.a.extent y)
    (val135 : t.mem.read64 (c.a.connection+1528) = c.a.q.finish.kill.free.live)
    (fit1544 : ∀ y, covers (c.a.connection+1544) 8 y → covers c.a.state c.a.extent y)
    (val137 : t.mem.read64 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor) :
    ∃ u, Segment c.base t (copyConnEvents c) u ∧ At c s u (c.base+592) ∧
      u.mem = ((((t.mem.write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok140 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get140 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val131
  have ok141 := (h.frame).write (c.frame+96) 8 (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m141 := poke t.mem (c.frame+96) (word (offset c.a.q))
  have fr141 : Same c s m141 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image141 := loaded e fr141
  have ok143 := (fr141).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m143 := poke m141 (c.frame+104) ((word (offset c.a.q) + 1520))
  have fr143 : Same c s m143 := Same.writeAt e fr141 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image143 := loaded e fr143
  have ok144 := (fr143).read (c.a.connection+1528) 8 (e.reads (c.a.connection+1528) (.inr (.stateWord fit1528)))
  have get144 : peek m143 (c.a.connection+1528) = c.a.q.finish.kill.free.live := by
    rw [readView]
    simp only [m141,m143,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy))), Unchanged.whole (p:=c.a.connection+1528) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1528) hy)))]
    exact val135
  have ok145 := (fr143).write (c.frame+176) 8 (e.writes (c.frame+176) (.inl ⟨176,by decide,by decide,by decide,rfl⟩))
  let m145 := poke m143 (c.frame+176) (c.a.q.finish.kill.free.live)
  have fr145 : Same c s m145 := Same.writeAt e fr143 (.inl ⟨176,by decide,by decide,by decide,rfl⟩) _
  have image145 := loaded e fr145
  have ok146 := (fr145).read (c.a.connection+1544) 8 (e.reads (c.a.connection+1544) (.inr (.stateWord fit1544)))
  have get146 : peek m145 (c.a.connection+1544) = c.a.q.finish.kill.free.cursor := by
    rw [readView]
    simp only [m141,m143,m145,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+176) (fun y hx hy => e.stackApart y (e.slot _ ⟨176,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+104) (fun y hx hy => e.stackApart y (e.slot _ ⟨104,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy))), Unchanged.whole (p:=c.a.connection+1544) (keepStore _ _ (p:=c.frame+96) (fun y hx hy => e.stackApart y (e.slot _ ⟨96,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1544) hy)))]
    exact val137
  have ok147 := (fr145).write (c.frame+184) 8 (e.writes (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  let m147 := poke m145 (c.frame+184) (c.a.q.finish.kill.free.cursor)
  have fr147 : Same c s m147 := Same.writeAt e fr145 (.inl ⟨184,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m141,m143,m145,m147] at image align in0 in3 in4 ok140 get140 ok141 image141 ok143 image143 ok144 get144 ok145 image145 ok146 get146 ok147
  let path : List (Fin 263) := [140, 141, 142, 143, 144, 145, 146, 147]
  have run : Located c.base t path ∧ trace c.base t path = (copyConnEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147]
  let u := roll c.base t path
  have raw : u.mem = m147 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147]
  have mem : u.mem = ((((t.mem.write64 (c.frame+96) (word (offset c.a.q))).write64 (c.frame+104) ((word (offset c.a.q) + 1520))).write64 (c.frame+176) (c.a.q.finish.kill.free.live)).write64 (c.frame+184) (c.a.q.finish.kill.free.cursor)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (word (offset c.a.q))) 104 (by decide) (by decide) (by decide) ((word (offset c.a.q) + 1520))) 176 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.live)) 184 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.cursor))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr147,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147] using h.keep.1,?_,?_⟩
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
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyConnEvents,m141,m143,m145,m147,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in4,ok140,get140,ok141,image141,ok143,image143,ok144,get144,ok145,image145,ok146,get146,ok147]


end Libp2p.YamuxFrame.ARM64
