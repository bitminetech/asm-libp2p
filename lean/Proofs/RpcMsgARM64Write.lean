import Models.RpcMsgARM64ExtraEvents
import Proofs.RpcMsgARM64Scratch

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem startAction (e : Boundary c s)
    (h : At c s t (c.base+876))
    (val209 : t.mem.read64 (c.frame+480) = x)
    (val210 : t.mem.read64 (c.frame+488) = y)
    (fit221 : c.a.editWord (x))
    (fit223 : c.a.editWord (x+8)) :
    ∃ u, Segment c.base t (startActionEvents c x) u ∧ At c s u (c.base+896) ∧
      u.mem = ((t.mem.write64 (x) (y)).write64 (x+8) ((16#64))) ∧
      u.readReg64 .x4 = x ∧
      u.readReg64 .x6 = y := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok219 := (h.frame).read (c.frame+480) 8 (e.reads (c.frame+480) (.inl ⟨480,by decide,by decide,by decide,rfl⟩))
  have get219 : peek t.mem (c.frame+480) = x := by
    rw [readView]
    exact val209
  have ok220 := (h.frame).read (c.frame+488) 8 (e.reads (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  have get220 : peek t.mem (c.frame+488) = y := by
    rw [readView]
    exact val210
  have ok221 := (h.frame).write (x) 8 (e.writes (x) (.inr fit221))
  let m221 := poke t.mem (x) (y)
  have fr221 : Same c s m221 := Same.writeAt e h.frame (.inr fit221) _
  have image221 := loaded e fr221
  have ok223 := (fr221).write (x+8) 8 (e.writes (x+8) (.inr fit223))
  let m223 := poke m221 (x+8) ((16#64))
  have fr223 : Same c s m223 := Same.writeAt e fr221 (.inr fit223) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m221,m223] at image align ok219 get219 ok220 get220 ok221 image221 ok223
  let path : List (Fin 253) := [219, 220, 221, 222, 223]
  have run : Located c.base t path ∧ trace c.base t path = (startActionEvents c x) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223]
  let u := roll c.base t path
  have raw : u.mem = m223 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223]
  have mem : u.mem = ((t.mem.write64 (x) (y)).write64 (x+8) ((16#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+8) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit223 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit221 y hx))))]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr223,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223] using h.keep.1,?_,?_⟩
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
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      startActionEvents,m221,m223,
      h.ipAt,h.stack,h.live,image,align,ok219,get219,ok220,get220,ok221,image221,ok223]


theorem giveHandles (e : Boundary c s)
    (h : At c s t (c.base+896))
    (in4 : t.readReg64 .x4 = x)
    (in6 : t.readReg64 .x6 = y)
    (val214 : t.mem.read64 (c.frame+104) = v)
    (fit225 : c.a.editWord (x+16))
    (val216 : t.mem.read64 (c.frame+48) = handle c.a.q)
    (fit227 : c.a.editWord (x+24)) :
    ∃ u, Segment c.base t (giveHandlesEvents c x) u ∧ At c s u (c.base+912) ∧
      u.mem = ((t.mem.write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) ∧
      u.readReg64 .x4 = x ∧
      u.readReg64 .x6 = y := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok224 := (h.frame).read (c.frame+104) 8 (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get224 : peek t.mem (c.frame+104) = v := by
    rw [readView]
    exact val214
  have ok225 := (h.frame).write (x+16) 8 (e.writes (x+16) (.inr fit225))
  let m225 := poke t.mem (x+16) (v)
  have fr225 : Same c s m225 := Same.writeAt e h.frame (.inr fit225) _
  have image225 := loaded e fr225
  have ok226 := (fr225).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get226 : peek m225 (c.frame+48) = handle c.a.q := by
    rw [readView]
    simp only [m225,writeView]
    rw [Unchanged.whole (p:=c.frame+48) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit225 y hx))))]
    exact val216
  have ok227 := (fr225).write (x+24) 8 (e.writes (x+24) (.inr fit227))
  let m227 := poke m225 (x+24) (handle c.a.q)
  have fr227 : Same c s m227 := Same.writeAt e fr225 (.inr fit227) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m225,m227] at image align in4 in6 ok224 get224 ok225 image225 ok226 get226 ok227
  let path : List (Fin 253) := [224, 225, 226, 227]
  have run : Located c.base t path ∧ trace c.base t path = (giveHandlesEvents c x) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227]
  let u := roll c.base t path
  have raw : u.mem = m227 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227]
  have mem : u.mem = ((t.mem.write64 (x+16) (v)).write64 (x+24) (handle c.a.q)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit227 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit225 y hx))))]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr227,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227] using h.keep.1,?_,?_⟩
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
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveHandlesEvents,m225,m227,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok224,get224,ok225,image225,ok226,get226,ok227]


theorem giveBody (e : Boundary c s) (off len n : Word)
    (h : At c s t (c.base+912))
    (in4 : t.readReg64 .x4 = x)
    (in6 : t.readReg64 .x6 = y)
    (val218 : t.mem.read64 (c.frame+472) = off)
    (fit229 : c.a.editWord (x+32))
    (val220 : t.mem.read64 (c.frame+80) = len)
    (fit231 : c.a.editWord (x+40))
    (val222 : t.mem.read64 (c.frame+128) = n)
    (fit233 : c.a.editWord (x+48)) :
    ∃ u, Segment c.base t (giveBodyEvents c x) u ∧ At c s u (c.base+936) ∧
      u.mem = (((t.mem.write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) ∧
      u.readReg64 .x4 = x ∧
      u.readReg64 .x6 = y := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok228 := (h.frame).read (c.frame+472) 8 (e.reads (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  have get228 : peek t.mem (c.frame+472) = off := by
    rw [readView]
    exact val218
  have ok229 := (h.frame).write (x+32) 8 (e.writes (x+32) (.inr fit229))
  let m229 := poke t.mem (x+32) (off)
  have fr229 : Same c s m229 := Same.writeAt e h.frame (.inr fit229) _
  have image229 := loaded e fr229
  have ok230 := (fr229).read (c.frame+80) 8 (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get230 : peek m229 (c.frame+80) = len := by
    rw [readView]
    simp only [m229,writeView]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
    exact val220
  have ok231 := (fr229).write (x+40) 8 (e.writes (x+40) (.inr fit231))
  let m231 := poke m229 (x+40) (len)
  have fr231 : Same c s m231 := Same.writeAt e fr229 (.inr fit231) _
  have image231 := loaded e fr231
  have ok232 := (fr231).read (c.frame+128) 8 (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get232 : peek m231 (c.frame+128) = n := by
    rw [readView]
    simp only [m229,m231,writeView]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit231 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
    exact val222
  have ok233 := (fr231).write (x+48) 8 (e.writes (x+48) (.inr fit233))
  let m233 := poke m231 (x+48) (n)
  have fr233 : Same c s m233 := Same.writeAt e fr231 (.inr fit233) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m229,m231,m233] at image align in4 in6 ok228 get228 ok229 image229 ok230 get230 ok231 image231 ok232 get232 ok233
  let path : List (Fin 253) := [228, 229, 230, 231, 232, 233]
  have run : Located c.base t path ∧ trace c.base t path = (giveBodyEvents c x) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233]
  let u := roll c.base t path
  have raw : u.mem = m233 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233]
  have mem : u.mem = (((t.mem.write64 (x+32) (off)).write64 (x+40) (len)).write64 (x+48) (n)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit233 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit231 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=x+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit229 y hx))))]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr233,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233] using h.keep.1,?_,?_⟩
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
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      giveBodyEvents,m229,m231,m233,
      h.ipAt,h.stack,h.live,image,align,in4,in6,ok228,get228,ok229,image229,ok230,get230,ok231,image231,ok232,get232,ok233]


end Libp2p.RpcMsg.ARM64
