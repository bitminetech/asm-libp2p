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


theorem copyStream (e : Boundary c s)
    (h : At c s t (c.base+516))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit24 : ∀ y, covers (c.a.row+24) 8 y → covers c.a.state c.a.extent y)
    (val119 : t.mem.read64 (c.a.row+24) = c.a.q.finish.kill.reset.flags)
    (fit96 : ∀ y, covers (c.a.row+96) 8 y → covers c.a.state c.a.extent y)
    (val121 : t.mem.read64 (c.a.row+96) = c.a.q.finish.kill.free.tail)
    (fit104 : ∀ y, covers (c.a.row+104) 8 y → covers c.a.state c.a.extent y)
    (val123 : t.mem.read64 (c.a.row+104) = c.a.q.finish.kill.free.bytes)
    (fit0 : ∀ y, covers (c.a.row) 8 y → covers c.a.state c.a.extent y)
    (val125 : t.mem.read64 (c.a.row) = x) :
    ∃ u, Segment c.base t (copyStreamEvents c) u ∧ At c s u (c.base+564) ∧
      u.mem = (((((t.mem.write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok129 := (h.frame).read (c.a.row+24) 8 (e.reads (c.a.row+24) (.inr (.stateWord fit24)))
  have get129 : peek t.mem (c.a.row+24) = c.a.q.finish.kill.reset.flags := by
    rw [readView]
    exact val119
  have ok130 := (h.frame).write (c.frame+128) 8 (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m130 := poke t.mem (c.frame+128) (c.a.q.finish.kill.reset.flags)
  have fr130 : Same c s m130 := Same.writeAt e h.frame (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image130 := loaded e fr130
  have ok131 := (fr130).read (c.a.row+96) 8 (e.reads (c.a.row+96) (.inr (.stateWord fit96)))
  have get131 : peek m130 (c.a.row+96) = c.a.q.finish.kill.free.tail := by
    rw [readView]
    simp only [m130,writeView]
    rw [Unchanged.whole (p:=c.a.row+96) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit96) hy)))]
    exact val121
  have ok132 := (fr130).write (c.frame+136) 8 (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m132 := poke m130 (c.frame+136) (c.a.q.finish.kill.free.tail)
  have fr132 : Same c s m132 := Same.writeAt e fr130 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  have image132 := loaded e fr132
  have ok133 := (fr132).read (c.a.row+104) 8 (e.reads (c.a.row+104) (.inr (.stateWord fit104)))
  have get133 : peek m132 (c.a.row+104) = c.a.q.finish.kill.free.bytes := by
    rw [readView]
    simp only [m130,m132,writeView]
    rw [Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy))), Unchanged.whole (p:=c.a.row+104) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit104) hy)))]
    exact val123
  have ok134 := (fr132).write (c.frame+144) 8 (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m134 := poke m132 (c.frame+144) (c.a.q.finish.kill.free.bytes)
  have fr134 : Same c s m134 := Same.writeAt e fr132 (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image134 := loaded e fr134
  have ok135 := (fr134).read (c.a.row) 8 (e.reads (c.a.row) (.inr (.stateWord fit0)))
  have get135 : peek m134 (c.a.row) = x := by
    rw [readView]
    simp only [m130,m132,m134,writeView]
    rw [Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+144) (fun y hx hy => e.stackApart y (e.slot _ ⟨144,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+136) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy))), Unchanged.whole (p:=c.a.row) (keepStore _ _ (p:=c.frame+128) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit0) hy)))]
    exact val125
  have ok138 := (fr134).write (c.frame+152) 8 (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m138 := poke m134 (c.frame+152) (((x <<< 32) >>> 32))
  have fr138 : Same c s m138 := Same.writeAt e fr134 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image138 := loaded e fr138
  have ok140 := (fr138).write (c.frame+192) 8 (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m140 := poke m138 (c.frame+192) ((-1#64))
  have fr140 : Same c s m140 := Same.writeAt e fr138 (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m130,m132,m134,m138,m140] at image align in0 in3 ok129 get129 ok130 image130 ok131 get131 ok132 image132 ok133 get133 ok134 image134 ok135 get135 ok138 image138 ok140
  let path : List (Fin 195) := [129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140]
  have run : Located c.base t path ∧ trace c.base t path = (copyStreamEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140]
  let u := roll c.base t path
  have raw : u.mem = m140 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140]
  have mem : u.mem = (((((t.mem.write64 (c.frame+128) (c.a.q.finish.kill.reset.flags)).write64 (c.frame+136) (c.a.q.finish.kill.free.tail)).write64 (c.frame+144) (c.a.q.finish.kill.free.bytes)).write64 (c.frame+152) (((x <<< 32) >>> 32))).write64 (c.frame+192) ((-1#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 128 (by decide) (by decide) (by decide) (c.a.q.finish.kill.reset.flags)) 136 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.tail)) 144 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.bytes)) 152 (by decide) (by decide) (by decide) (((x <<< 32) >>> 32))) 192 (by decide) (by decide) (by decide) ((-1#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr140,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140] using h.keep.1,?_,?_⟩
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
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      copyStreamEvents,m130,m132,m134,m138,m140,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok129,get129,ok130,image130,ok131,get131,ok132,image132,ok133,get133,ok134,image134,ok135,get135,ok138,image138,ok140]


theorem loadPrev (e : Boundary c s)
    (h : At c s t (c.base+564))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (fit120 : ∀ y, covers (c.a.row+120) 8 y → covers c.a.state c.a.extent y)
    (val131 : t.mem.read64 (c.a.row+120) = c.a.q.finish.kill.free.prev)
    (fit1312 : ∀ y, covers (c.a.state+1312) 8 y → covers c.a.state c.a.extent y)
    (val133 : t.mem.read64 (c.a.state+1312) = word c.a.q.finish.kill.free.streams) :
    ∃ u, Segment c.base t (loadPrevEvents c) u ∧ At c s u (c.base+576) ∧
      u.mem = (t.mem.write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams ∧
      u.readReg64 .x7 = c.a.q.finish.kill.free.prev := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok141 := (h.frame).read (c.a.row+120) 8 (e.reads (c.a.row+120) (.inr (.stateWord fit120)))
  have get141 : peek t.mem (c.a.row+120) = c.a.q.finish.kill.free.prev := by
    rw [readView]
    exact val131
  have ok142 := (h.frame).write (c.frame+168) 8 (e.writes (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  let m142 := poke t.mem (c.frame+168) (c.a.q.finish.kill.free.prev)
  have fr142 : Same c s m142 := Same.writeAt e h.frame (.inl ⟨168,by decide,by decide,by decide,rfl⟩) _
  have image142 := loaded e fr142
  have ok143 := (fr142).read (c.a.state+1312) 8 (e.reads (c.a.state+1312) (.inr (.stateWord fit1312)))
  have get143 : peek m142 (c.a.state+1312) = word c.a.q.finish.kill.free.streams := by
    rw [readView]
    simp only [m142,writeView]
    rw [Unchanged.whole (p:=c.a.state+1312) (keepStore _ _ (p:=c.frame+168) (fun y hx hy => e.stackApart y (e.slot _ ⟨168,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1312) hy)))]
    exact val133
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m142] at image align in0 in3 ok141 get141 ok142 image142 ok143 get143
  let path : List (Fin 195) := [141, 142, 143]
  have run : Located c.base t path ∧ trace c.base t path = (loadPrevEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143]
  let u := roll c.base t path
  have raw : u.mem = m142 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143]
  have mem : u.mem = (t.mem.write64 (c.frame+168) (c.a.q.finish.kill.free.prev)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 168 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.prev))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr142,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143] using h.keep.1,?_,?_⟩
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
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadPrevEvents,m142,
      h.ipAt,h.stack,h.live,image,align,in0,in3,ok141,get141,ok142,image142,ok143,get143]


theorem linkPrev (e : Boundary c s)
    (h : At c s t (c.base+584))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (in7 : t.readReg64 .x7 = c.a.q.finish.kill.free.prev) :
    ∃ u, Segment c.base t (linkPrevEvents c) u ∧ At c s u (c.base+604) ∧
      u.mem = (t.mem.write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok150 := (h.frame).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m150 := poke t.mem (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))
  have fr150 : Same c s m150 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m150] at image align in0 in3 in5 in7 ok150
  let path : List (Fin 195) := [146, 147, 148, 149, 150]
  have run : Located c.base t path ∧ trace c.base t path = (linkPrevEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150]
  let u := roll c.base t path
  have raw : u.mem = m150 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150]
  have mem : u.mem = (t.mem.write64 (c.frame+104) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.prev * (368#64)) + word c.a.q.finish.kill.free.streams) + 112)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr150,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150] using h.keep.1,?_,?_⟩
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
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkPrevEvents,m150,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok150]


theorem loadNext (e : Boundary c s)
    (h : At c s t (c.base+604))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (fit112 : ∀ y, covers (c.a.row+112) 8 y → covers c.a.state c.a.extent y)
    (val141 : t.mem.read64 (c.a.row+112) = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base t (loadNextEvents c) u ∧ At c s u (c.base+620) ∧
      u.mem = ((t.mem.write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row ∧
      u.readReg64 .x5 = word c.a.q.finish.kill.free.streams ∧
      u.readReg64 .x7 = c.a.q.finish.kill.free.next := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok151 := (h.frame).read (c.a.row+112) 8 (e.reads (c.a.row+112) (.inr (.stateWord fit112)))
  have get151 : peek t.mem (c.a.row+112) = c.a.q.finish.kill.free.next := by
    rw [readView]
    exact val141
  have ok152 := (h.frame).write (c.frame+160) 8 (e.writes (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  let m152 := poke t.mem (c.frame+160) (c.a.q.finish.kill.free.next)
  have fr152 : Same c s m152 := Same.writeAt e h.frame (.inl ⟨160,by decide,by decide,by decide,rfl⟩) _
  have image152 := loaded e fr152
  have ok154 := (fr152).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m154 := poke m152 (c.frame+112) ((0#64))
  have fr154 : Same c s m154 := Same.writeAt e fr152 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m152,m154] at image align in0 in3 in5 ok151 get151 ok152 image152 ok154
  let path : List (Fin 195) := [151, 152, 153, 154]
  have run : Located c.base t path ∧ trace c.base t path = (loadNextEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154]
  let u := roll c.base t path
  have raw : u.mem = m154 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154]
  have mem : u.mem = ((t.mem.write64 (c.frame+160) (c.a.q.finish.kill.free.next)).write64 (c.frame+112) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 160 (by decide) (by decide) (by decide) (c.a.q.finish.kill.free.next)) 112 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr154,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154] using h.keep.1,?_,?_⟩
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
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      loadNextEvents,m152,m154,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,ok151,get151,ok152,image152,ok154]


theorem linkNext (e : Boundary c s)
    (h : At c s t (c.base+628))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in3 : t.readReg64 .x3 = c.a.row)
    (in5 : t.readReg64 .x5 = word c.a.q.finish.kill.free.streams)
    (in7 : t.readReg64 .x7 = c.a.q.finish.kill.free.next) :
    ∃ u, Segment c.base t (linkNextEvents c) u ∧ At c s u (c.base+648) ∧
      u.mem = (t.mem.write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) ∧
      u.readReg64 .x0 = c.a.state ∧
      u.readReg64 .x3 = c.a.row := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok161 := (h.frame).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m161 := poke t.mem (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))
  have fr161 : Same c s m161 := Same.writeAt e h.frame (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m161] at image align in0 in3 in5 in7 ok161
  let path : List (Fin 195) := [157, 158, 159, 160, 161]
  have run : Located c.base t path ∧ trace c.base t path = (linkNextEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161]
  let u := roll c.base t path
  have raw : u.mem = m161 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161]
  have mem : u.mem = (t.mem.write64 (c.frame+112) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e h.saved 112 (by decide) (by decide) (by decide) ((((c.a.q.finish.kill.free.next * (368#64)) + word c.a.q.finish.kill.free.streams) + 120)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr161,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161] using h.keep.1,?_,?_⟩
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
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      linkNextEvents,m161,
      h.ipAt,h.stack,h.live,image,align,in0,in3,in5,in7,ok161]


end Libp2p.MplexFrame.ARM64
