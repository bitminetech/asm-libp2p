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


theorem copyStream (e : Boundary c s)
    (h : At c s t (c.base+592))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val139 : t.mem.read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val141 : t.mem.read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val143 : t.mem.read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val145 : t.mem.read64 (c.a.row) = x) :
    ∃ u, Segment c.base t (copyStreamEvents c) u ∧ At c s u (c.base+640) ∧
      u.mem = (((((t.mem.write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok148 := (h.frame).read (c.a.row+24) 8 (e.reads (c.a.row+24) (.inr (.stateWord fit24)))
  have get148 : peek t.mem (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    exact val139
  have ok149 := (h.frame).write (c.frame+128) 8 (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m149 := poke t.mem (c.frame+128) (c.a.q.finish.kill.reset.flags)
  have fr149 : Same c s m149 := Same.writeAt e h.frame (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image149 := loaded e fr149
  have ok150 := (fr149).read (c.a.row+96) 8 (e.reads (c.a.row+96) (.inr (.stateWord fit96)))
  have get150 : peek m149 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m149,writeView]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val141
  have ok151 := (fr149).write (c.frame+136) 8 (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m151 := poke m149 (c.frame+136) (c.a.q.finish.kill.free.tail)
  have fr151 : Same c s m151 := Same.writeAt e fr149 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image151 := loaded e fr151
  have ok152 := (fr151).read (c.a.row+104) 8 (e.reads (c.a.row+104) (.inr (.stateWord fit104)))
  have get152 : peek m151 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m149,m151,writeView]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val143
  have ok153 := (fr151).write (c.frame+144) 8 (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m153 := poke m151 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  have fr153 : Same c s m153 := Same.writeAt e fr151 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image153 := loaded e fr153
  have ok154 := (fr153).read (c.a.row) 8 (e.reads (c.a.row) (.inr (.stateWord fit0)))
  have get154 : peek m153 (c.a.row) = x := by
    rw [readView]
    simp only [m149,m151,m153,writeView]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val145
  have ok157 := (fr153).write (c.frame+152) 8 (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m157 := poke m153 (c.frame+152) (((x <<< 32) >>> 32))
  have fr157 : Same c s m157 := Same.writeAt e fr153 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image157 := loaded e fr157
  have ok159 := (fr157).write (c.frame+192) 8 (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m159 := poke m157 (c.frame+192) ((-1#64))
  have fr159 : Same c s m159 := Same.writeAt e fr157 (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m149,m151,m153,m157,m159] at image align in0 in3 ok148 get148 ok149 image149 ok150 get150 ok151 image151 ok152 get152 ok153 image153 ok154 get154 ok157 image157 ok159
  let path : List (Fin 263) := [148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
  have run : Located c.base t path ∧ trace c.base t path = (copyStreamEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159]
  let u := roll c.base t path
  have raw : u.mem = m159 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159]
  have mem : u.mem = (((((t.mem.write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr159,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159] using h.keep.1,?_,?_⟩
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
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m149,m151,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok148,get148,ok149,image149,ok150,get150,ok151,image151,ok152,get152,ok153,image153,ok154,get154,ok157,image157,ok159]


theorem loadPrev (e : Boundary c s)
    (h : At c s t (c.base+640))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val151 : t.mem.read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val153 : t.mem.read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment c.base t (loadPrevEvents c) u ∧ At c s u (c.base+652) ∧
      u.mem = (t.mem.write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams ∧
      u.readReg64 .x7 = c.a.q.finish.kill.free.prev := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok160 := (h.frame).read (c.a.row+120) 8 (e.reads (c.a.row+120) (.inr (.stateWord fit120)))
  have get160 : peek t.mem (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    exact val151
  have ok161 := (h.frame).write (c.frame+168) 8 (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m161 := poke t.mem (c.frame+168) (c.a.q.finish.kill.free.prev)
  have fr161 : Same c s m161 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image161 := loaded e fr161
  have ok162 := (fr161).read (c.a.state+1312) 8 (e.reads (c.a.state+1312) (.inr (.stateWord fit1312)))
  have get162 : peek m161 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m161,writeView]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val153
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m161] at image align in0 in3 ok160 get160 ok161 image161 ok162 get162
  let path : List (Fin 263) := [160, 161, 162]
  have run : Located c.base t path ∧ trace c.base t path = (loadPrevEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162]
  let u := roll c.base t path
  have raw : u.mem = m161 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162]
  have mem : u.mem = (t.mem.write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr161,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162] using h.keep.1,?_,?_⟩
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
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok160,get160,ok161,image161,ok162,get162]


theorem linkPrev (e : Boundary c s)
    (h : At c s t (c.base+660))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (in7 : t.readReg64 .x7 = c.a.q.finish.kill.free.prev) :
    ∃ u, Segment c.base t (linkPrevEvents c) u ∧ At c s u (c.base+680) ∧
      u.mem = (t.mem.write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok169 := (h.frame).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m169 := poke t.mem (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr169 : Same c s m169 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m169] at image align in0 in3 in5 in7 ok169
  let path : List (Fin 263) := [165, 166, 167, 168, 169]
  have run : Located c.base t path ∧ trace c.base t path = (linkPrevEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169]
  let u := roll c.base t path
  have raw : u.mem = m169 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169]
  have mem : u.mem = (t.mem.write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr169,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169] using h.keep.1,?_,?_⟩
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
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m169,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok169]


theorem loadNext (e : Boundary c s)
    (h : At c s t (c.base+680))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val161 : t.mem.read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base t (loadNextEvents c) u ∧ At c s u (c.base+696) ∧
      u.mem = ((t.mem.write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams ∧
      u.readReg64 .x7 = c.a.q.finish.kill.free.next := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok170 := (h.frame).read (c.a.row+112) 8 (e.reads (c.a.row+112) (.inr (.stateWord fit112)))
  have get170 : peek t.mem (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    exact val161
  have ok171 := (h.frame).write (c.frame+160) 8 (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m171 := poke t.mem (c.frame+160) (c.a.q.finish.kill.free.next)
  have fr171 : Same c s m171 := Same.writeAt e h.frame (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image171 := loaded e fr171
  have ok173 := (fr171).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m173 := poke m171 (c.frame+112) ((0#64))
  have fr173 : Same c s m173 := Same.writeAt e fr171 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m171,m173] at image align in0 in3 in5 ok170 get170 ok171 image171 ok173
  let path : List (Fin 263) := [170, 171, 172, 173]
  have run : Located c.base t path ∧ trace c.base t path = (loadNextEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173]
  let u := roll c.base t path
  have raw : u.mem = m173 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173]
  have mem : u.mem = ((t.mem.write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr173,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173] using h.keep.1,?_,?_⟩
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
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m171,m173,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok170,get170,ok171,image171,ok173]


theorem linkNext (e : Boundary c s)
    (h : At c s t (c.base+704))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (in7 : t.readReg64 .x7 = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base t (linkNextEvents c) u ∧ At c s u (c.base+724) ∧
      u.mem = (t.mem.write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok180 := (h.frame).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m180 := poke t.mem (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr180 : Same c s m180 := Same.writeAt e h.frame (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m180] at image align in0 in3 in5 in7 ok180
  let path : List (Fin 263) := [176, 177, 178, 179, 180]
  have run : Located c.base t path ∧ trace c.base t path = (linkNextEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180]
  let u := roll c.base t path
  have raw : u.mem = m180 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180]
  have mem : u.mem = (t.mem.write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr180,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180] using h.keep.1,?_,?_⟩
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
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m180,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok180]


end Libp2p.YamuxFrame.ARM64
