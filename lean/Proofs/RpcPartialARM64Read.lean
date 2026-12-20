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


theorem emptyFields (e : Boundary c s)
    (h : At c s t (c.base+112)) :
    ∃ u, Segment c.base t (emptyFieldsEvents c) u ∧ At c s u (c.base+152) ∧
      u.mem = (((((((((t.mem.write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok29 := (h.frame).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m29 := poke t.mem (c.frame+72) ((0#64))
  have fr29 : Same c s m29 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image29 := loaded e fr29
  have ok30 := (fr29).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m30 := poke m29 (c.frame+80) ((0#64))
  have fr30 : Same c s m30 := Same.writeAt e fr29 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image30 := loaded e fr30
  have ok31 := (fr30).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m31 := poke m30 (c.frame+88) ((0#64))
  have fr31 : Same c s m31 := Same.writeAt e fr30 (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image31 := loaded e fr31
  have ok32 := (fr31).write (c.frame+96) 8 (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m32 := poke m31 (c.frame+96) ((0#64))
  have fr32 : Same c s m32 := Same.writeAt e fr31 (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image32 := loaded e fr32
  have ok33 := (fr32).write (c.frame+104) 8 (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m33 := poke m32 (c.frame+104) ((0#64))
  have fr33 : Same c s m33 := Same.writeAt e fr32 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image33 := loaded e fr33
  have ok34 := (fr33).write (c.frame+112) 8 (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m34 := poke m33 (c.frame+112) ((0#64))
  have fr34 : Same c s m34 := Same.writeAt e fr33 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  have image34 := loaded e fr34
  have ok35 := (fr34).write (c.frame+120) 8 (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m35 := poke m34 (c.frame+120) ((0#64))
  have fr35 : Same c s m35 := Same.writeAt e fr34 (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image35 := loaded e fr35
  have ok36 := (fr35).write (c.frame+128) 8 (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m36 := poke m35 (c.frame+128) ((0#64))
  have fr36 : Same c s m36 := Same.writeAt e fr35 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image36 := loaded e fr36
  have ok37 := (fr36).write (c.frame+136) 8 (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m37 := poke m36 (c.frame+136) ((0#64))
  have fr37 : Same c s m37 := Same.writeAt e fr36 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m29,m30,m31,m32,m33,m34,m35,m36,m37] at image align ok29 image29 ok30 image30 ok31 image31 ok32 image32 ok33 image33 ok34 image34 ok35 image35 ok36 image36 ok37
  let path : List (Fin 206) := [28, 29, 30, 31, 32, 33, 34, 35, 36, 37]
  have run : Located c.base t path ∧ trace c.base t path = (emptyFieldsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37]
  let u := roll c.base t path
  have raw : u.mem = m37 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37]
  have mem : u.mem = (((((((((t.mem.write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 96 (by decide) (by decide) (by decide) ((0#64))) 104 (by decide) (by decide) (by decide) ((0#64))) 112 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64))) 136 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr37,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37] using h.keep.1,?_,?_⟩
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
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      emptyFieldsEvents,m29,m30,m31,m32,m33,m34,m35,m36,m37,
      h.ipAt,h.stack,h.live,image,align,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36,image36,ok37]


theorem fieldArgs (e : Boundary c s)
    (h : At c s t (c.base+152))
    (val36 : t.mem.read64 (c.frame+56) = x)
    (val41 : t.mem.read64 (c.frame+64) = y) :
    ∃ u, Segment c.base t (fieldArgsEvents c) u ∧ At c s u (c.base+188) ∧
      u.mem = ((t.mem.write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.readReg64 .x0 = ((c.a.state + x) &&& (-8)) ∧
      u.readReg64 .x1 = c.frame+144 := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok38 := (h.frame).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get38 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok39 := (h.frame).read (c.frame+56) 8 (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get39 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val36
  have ok43 := (h.frame).write (c.frame+144) 8 (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m43 := poke t.mem (c.frame+144) ((x &&& 7))
  have fr43 : Same c s m43 := Same.writeAt e h.frame (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image43 := loaded e fr43
  have ok44 := (fr43).read (c.frame+64) 8 (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get44 : peek m43 (c.frame+64) = y := by
    rw [readView]
    simp only [m43,writeView]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val41
  have ok45 := (fr43).write (c.frame+152) 8 (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m45 := poke m43 (c.frame+152) (y)
  have fr45 : Same c s m45 := Same.writeAt e fr43 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image45 := loaded e fr45
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m43,m45] at image align ok38 get38 ok39 get39 ok43 image43 ok44 get44 ok45 image45
  let path : List (Fin 206) := [38, 39, 40, 41, 42, 43, 44, 45, 46]
  have run : Located c.base t path ∧ trace c.base t path = (fieldArgsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45]
  let u := roll c.base t path
  have raw : u.mem = m45 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45]
  have mem : u.mem = ((t.mem.write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr45,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45] using h.keep.1,?_,?_⟩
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
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldArgsEvents,m43,m45,
      h.ipAt,h.stack,h.live,image,align,ok38,get38,ok39,get39,ok43,image43,ok44,get44,ok45,image45]


theorem fieldStatus (e : Boundary c s)
    (h : At c s t (c.base+192))
    (val45 : t.mem.read64 (c.frame+144) = x) :
    ∃ u, Segment c.base t (fieldStatusEvents c) u ∧ At c s u (c.base+196) ∧
      u.mem = t.mem ∧
      u.readReg64 .x4 = x := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok48 := (h.frame).read (c.frame+144) 8 (e.reads (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  have get48 : peek t.mem (c.frame+144) = x := by
    rw [readView]
    exact val45
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at image align ok48 get48
  let path : List (Fin 206) := [48]
  have run : Located c.base t path ∧ trace c.base t path = (fieldStatusEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48]
  let u := roll c.base t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48]
  have mem : u.mem = t.mem := by
    rw [raw]
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48] using h.keep.1,?_,?_⟩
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
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,align,ok48,get48]


end Libp2p.RpcPartial.ARM64
