import Models.ConnTeardownARM64Events
import Proofs.ConnTeardownARM64Facts

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c s) : Inputs c.a s.mem.read64 := by
  exact e.inputs

theorem kept.trans {v : State} (a : kept s t) (b : kept t v) : kept s v :=
  ⟨b.1.trans a.1, fun j u w => (b.2.1 j u w).trans (a.2.1 j u w),
    fun j u w => (b.2.2 j u w).trans (a.2.2 j u w)⟩

def prologue0Events (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8])]

private theorem first0 (ip : s.pc = c.base)
    (stack : s.sp = c.stack)
    (live : s.status = .Running)
    (code : HasImage c.base s.mem)
    (aligned : c.frame.toNat % 16 = 0)
    (savedLink : s.readReg64 .lr = c.caller)
    (entryAligned : c.stack.toNat % 16 = 0)
    (state : s.readReg64 .x0 = c.a.state)
    (input : s.readReg64 .x1 = c.a.input)
    (actions : s.readReg64 .x2 = c.a.actions)
    (now : s.readReg64 .x3 = c.a.now)
    (wr0 : s.mem.canWrite (c.frame) 8 = true)
    (wr1 : s.mem.canWrite (c.frame+8) 8 = true)
    (img1 : HasImage c.base (poke (poke s.mem (c.frame) (s.readReg64 .x29)) (c.frame+8) (c.caller)))
    (wr2 : (poke (poke s.mem (c.frame) (s.readReg64 .x29)) (c.frame+8) (c.caller)).canWrite (c.frame+16) 8 = true)
    (img2 : HasImage c.base (poke (poke (poke s.mem (c.frame) (s.readReg64 .x29)) (c.frame+8) (c.caller)) (c.frame+16) (c.a.state)))
    (wr3 : (poke (poke (poke s.mem (c.frame) (s.readReg64 .x29)) (c.frame+8) (c.caller)) (c.frame+16) (c.a.state)).canWrite (c.frame+24) 8 = true) :
    ∃ t, Segment c.base s (prologue0Events c) t ∧ t.pc = c.base+16 ∧
      t.sp = c.frame ∧ t.status = .Running ∧ t.mem = (poke (poke (poke (poke s.mem (c.frame) (s.readReg64 .x29)) (c.frame+8) (c.caller)) (c.frame+16) (c.a.state)) (c.frame+24) (c.a.actions)) ∧ kept s t ∧ t.readReg64 .x1 = c.a.input ∧ t.readReg64 .x3 = c.a.now := by
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) entryAligned
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) aligned
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at ip stack live code aligned savedLink entryAligned state input actions now wr0 wr1 img1 wr2 img2 wr3 alignstack alignframe
  let path : List (Fin 216) := [0, 1, 2, 3]
  have run : Located c.base s path ∧ trace c.base s path = (prologue0Events c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue0Events,
      ip,stack,live,code,aligned,savedLink,entryAligned,state,input,actions,now,wr0,wr1,img1,wr2,img2,wr3,alignstack,alignframe]
  let t := roll c.base s path
  have keep : kept s t := by
    refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue0Events,
      ip,stack,live,code,aligned,savedLink,entryAligned,state,input,actions,now,wr0,wr1,img1,wr2,img2,wr3,alignstack,alignframe],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue0Events,
      ip,stack,live,code,aligned,savedLink,entryAligned,state,input,actions,now,wr0,wr1,img1,wr2,img2,wr3,alignstack,alignframe]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue0Events,
      ip,stack,live,code,aligned,savedLink,entryAligned,state,input,actions,now,wr0,wr1,img1,wr2,img2,wr3,alignstack,alignframe]
  refine ⟨t,run.2 ▸ run.1.run,?_,?_,?_,?_,keep,?_,?_⟩
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue0Events,
      ip,stack,live,code,aligned,savedLink,entryAligned,state,input,actions,now,wr0,wr1,img1,wr2,img2,wr3,alignstack,alignframe]

def prologue1Events (c : Call) : List Observation :=
  [(c.base+16,[.read (c.a.now) 8]),
   (c.base+20,[.write (c.frame+32) 8])]

private theorem first4 (ip : s.pc = c.base+16)
    (stack : s.sp = c.frame)
    (live : s.status = .Running)
    (code : HasImage c.base s.mem)
    (aligned : c.frame.toNat % 16 = 0)
    (input : s.readReg64 .x1 = c.a.input)
    (now : s.readReg64 .x3 = c.a.now)
    (permitted : s.mem.canRead (c.a.now) 8 = true)
    (value : peek s.mem (c.a.now) = c.a.q.now)
    (wr4 : s.mem.canWrite (c.frame+32) 8 = true) :
    ∃ t, Segment c.base s (prologue1Events c) t ∧ t.pc = c.base+24 ∧
      t.sp = c.frame ∧ t.status = .Running ∧ t.mem = (poke s.mem (c.frame+32) (c.a.q.now)) ∧ kept s t ∧ t.readReg64 .x1 = c.a.input := by
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) aligned
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at ip stack live code aligned input now permitted value wr4 alignframe
  let path : List (Fin 216) := [4, 5]
  have run : Located c.base s path ∧ trace c.base s path = (prologue1Events c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue1Events,
      ip,stack,live,code,aligned,input,now,permitted,value,wr4,alignframe]
  let t := roll c.base s path
  have keep : kept s t := by
    refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue1Events,
      ip,stack,live,code,aligned,input,now,permitted,value,wr4,alignframe],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue1Events,
      ip,stack,live,code,aligned,input,now,permitted,value,wr4,alignframe]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue1Events,
      ip,stack,live,code,aligned,input,now,permitted,value,wr4,alignframe]
  refine ⟨t,run.2 ▸ run.1.run,?_,?_,?_,?_,keep,?_⟩
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue1Events,
      ip,stack,live,code,aligned,input,now,permitted,value,wr4,alignframe]

def prologue2Events (c : Call) : List Observation :=
  [(c.base+24,[.read (c.a.input) 8]),
   (c.base+28,[.write (c.frame+40) 8])]

private theorem first6 (ip : s.pc = c.base+24)
    (stack : s.sp = c.frame)
    (live : s.status = .Running)
    (code : HasImage c.base s.mem)
    (aligned : c.frame.toNat % 16 = 0)
    (input : s.readReg64 .x1 = c.a.input)
    (permitted : s.mem.canRead (c.a.input) 8 = true)
    (value : peek s.mem (c.a.input) = c.a.q.reason)
    (wr5 : s.mem.canWrite (c.frame+40) 8 = true) :
    ∃ t, Segment c.base s (prologue2Events c) t ∧ t.pc = c.base+32 ∧
      t.sp = c.frame ∧ t.status = .Running ∧ t.mem = (poke s.mem (c.frame+40) (c.a.q.reason)) ∧ kept s t ∧ t.readReg64 .x1 = c.a.input := by
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) aligned
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at ip stack live code aligned input permitted value wr5 alignframe
  let path : List (Fin 216) := [6, 7]
  have run : Located c.base s path ∧ trace c.base s path = (prologue2Events c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue2Events,
      ip,stack,live,code,aligned,input,permitted,value,wr5,alignframe]
  let t := roll c.base s path
  have keep : kept s t := by
    refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue2Events,
      ip,stack,live,code,aligned,input,permitted,value,wr5,alignframe],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue2Events,
      ip,stack,live,code,aligned,input,permitted,value,wr5,alignframe]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue2Events,
      ip,stack,live,code,aligned,input,permitted,value,wr5,alignframe]
  refine ⟨t,run.2 ▸ run.1.run,?_,?_,?_,?_,keep,?_⟩
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue2Events,
      ip,stack,live,code,aligned,input,permitted,value,wr5,alignframe]

def prologue3Events (c : Call) : List Observation :=
  [(c.base+32,[.read (c.a.input+8) 8]),
   (c.base+36,[.write (c.frame+48) 8])]

private theorem first8 (ip : s.pc = c.base+32)
    (stack : s.sp = c.frame)
    (live : s.status = .Running)
    (code : HasImage c.base s.mem)
    (aligned : c.frame.toNat % 16 = 0)
    (input : s.readReg64 .x1 = c.a.input)
    (permitted : s.mem.canRead (c.a.input+8) 8 = true)
    (value : peek s.mem (c.a.input+8) = word (conn c.a.q))
    (wr6 : s.mem.canWrite (c.frame+48) 8 = true) :
    ∃ t, Segment c.base s (prologue3Events c) t ∧ t.pc = c.base+40 ∧
      t.sp = c.frame ∧ t.status = .Running ∧ t.mem = (poke s.mem (c.frame+48) (word (conn c.a.q))) ∧ kept s t := by
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) aligned
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at ip stack live code aligned input permitted value wr6 alignframe
  let path : List (Fin 216) := [8, 9]
  have run : Located c.base s path ∧ trace c.base s path = (prologue3Events c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue3Events,
      ip,stack,live,code,aligned,input,permitted,value,wr6,alignframe]
  let t := roll c.base s path
  have keep : kept s t := by
    refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue3Events,
      ip,stack,live,code,aligned,input,permitted,value,wr6,alignframe],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue3Events,
      ip,stack,live,code,aligned,input,permitted,value,wr6,alignframe]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue3Events,
      ip,stack,live,code,aligned,input,permitted,value,wr6,alignframe]
  refine ⟨t,run.2 ▸ run.1.run,?_,?_,?_,?_,keep⟩
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prologue3Events,
      ip,stack,live,code,aligned,input,permitted,value,wr6,alignframe]

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ At c s t (c.base+40) ∧
      Untouched c.a s.mem t.mem := by
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  let m0 := poke s.mem (c.frame) (s.readReg64 .x29)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl ⟨0,by decide,by decide,by decide,by simp [word]⟩) _
  have u0 : Untouched c.a s.mem (view m0) :=
    (localUntouched e s.mem ⟨0,by decide,by decide,by decide,by simp [word]⟩ _)
  have wr0 := (e.writes (c.frame) (.inl ⟨0,by decide,by decide,by decide,by simp [word]⟩))
  let m1 := poke m0 (c.frame+8) (c.caller)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl ⟨8,by decide,by decide,by decide,rfl⟩) _
  have u1 : Untouched c.a s.mem (view m1) :=
    u0.trans (localUntouched e m0 ⟨8,by decide,by decide,by decide,rfl⟩ _)
  have wr1 := e.writes (c.frame+8) (.inl ⟨8,by decide,by decide,by decide,rfl⟩)
  have image1 := loaded e f1
  let m2 := poke m1 (c.frame+16) (c.a.state)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inl ⟨16,by decide,by decide,by decide,rfl⟩) _
  have u2 : Untouched c.a s.mem (view m2) :=
    u1.trans (localUntouched e m1 ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have wr2 := (f1).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have image2 := loaded e f2
  let m3 := poke m2 (c.frame+24) (c.a.actions)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inl ⟨24,by decide,by decide,by decide,rfl⟩) _
  have u3 : Untouched c.a s.mem (view m3) :=
    u2.trans (localUntouched e m2 ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have wr3 := (f2).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have image3 := loaded e f3
  have rd32 := (f3).read (c.a.now) 8 (e.reads (c.a.now) (.inr (.now)))
  have val32 : peek m3 (c.a.now) = c.a.q.now := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.now) (m:=s.mem) (t:=m3)
      (fun x hx => u3 x (Args.readable e.geometry .now hx))).trans (initialData e).now
  let m4 := poke m3 (c.frame+32) (c.a.q.now)
  have f4 : Same c s m4 := Same.writeAt e f3 (.inl ⟨32,by decide,by decide,by decide,rfl⟩) _
  have u4 : Untouched c.a s.mem (view m4) :=
    u3.trans (localUntouched e m3 ⟨32,by decide,by decide,by decide,rfl⟩ _)
  have wr4 := (f3).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have image4 := loaded e f4
  have rd40 := (f4).read (c.a.input) 8 (e.reads (c.a.input) (.inr (.input)))
  have val40 : peek m4 (c.a.input) = c.a.q.reason := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input) (m:=s.mem) (t:=m4)
      (fun x hx => u4 x (Args.readable e.geometry .input hx))).trans (initialData e).reason
  let m5 := poke m4 (c.frame+40) (c.a.q.reason)
  have f5 : Same c s m5 := Same.writeAt e f4 (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  have u5 : Untouched c.a s.mem (view m5) :=
    u4.trans (localUntouched e m4 ⟨40,by decide,by decide,by decide,rfl⟩ _)
  have wr5 := (f4).write (c.frame+40) 8 (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  have image5 := loaded e f5
  have rd48 := (f5).read (c.a.input+8) 8 (e.reads (c.a.input+8) (.inr (.offset)))
  have val48 : peek m5 (c.a.input+8) = word (conn c.a.q) := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input+8) (m:=s.mem) (t:=m5)
      (fun x hx => u5 x (Args.readable e.geometry .offset hx))).trans (initialData e).offset
  let m6 := poke m5 (c.frame+48) (word (conn c.a.q))
  have f6 : Same c s m6 := Same.writeAt e f5 (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have u6 : Untouched c.a s.mem (view m6) :=
    u5.trans (localUntouched e m5 ⟨48,by decide,by decide,by decide,rfl⟩ _)
  have wr6 := (f5).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have hs : Slots c s (view m6) := by
    simp only [m0,m1,m2,m3,m4,m5,m6,writeView]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
    · rw [savedWord e _ (c.frame+48) (c.frame) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+8) (c.frame) _ ⟨8,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+8) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+8) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+8) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+8) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+16) (c.frame+8) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+16) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+16) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+16) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+24) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+32) (c.frame+24) _ ⟨32,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+32) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedWord e _ (c.frame+48) (c.frame+40) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]),
            savedHere]
    · rw [savedHere]
  obtain ⟨t4,run4,pc4,sp4,live4,mem4,keep4,input4,now4⟩ := first0 (c:=c) (s:=s) e.start e.sp e.live e.code e.aligned e.link e.alignment e.state e.input e.actions e.now wr0 wr1 image1 wr2 image2 wr3
  obtain ⟨t6,run6,pc6,sp6,live6,mem6,keep6,input6⟩ := first4 (c:=c) (s:=t4) pc4 sp4 live4 (by rw [mem4];exact image3) e.aligned input4 now4 (by rw [mem4];exact rd32) (by rw [mem4];exact val32) (by rw [mem4];exact wr4)
  rw [mem4] at mem6
  obtain ⟨t8,run8,pc8,sp8,live8,mem8,keep8,input8⟩ := first6 (c:=c) (s:=t6) pc6 sp6 live6 (by rw [mem6];exact image4) e.aligned input6 (by rw [mem6];exact rd40) (by rw [mem6];exact val40) (by rw [mem6];exact wr5)
  rw [mem6] at mem8
  obtain ⟨t10,run10,pc10,sp10,live10,mem10,keep10⟩ := first8 (c:=c) (s:=t8) pc8 sp8 live8 (by rw [mem8];exact image5) e.aligned input8 (by rw [mem8];exact rd48) (by rw [mem8];exact val48) (by rw [mem8];exact wr6)
  rw [mem8] at mem10
  refine ⟨t10, ?_, ⟨⟨live10,by rw [mem10]; exact f6,((keep4.trans keep6).trans keep8).trans keep10,
    by rw [mem10]; exact hs⟩,pc10,sp10⟩,by rw [mem10];exact u6⟩
  exact ((run4.append run6).append run8).append run10

end Libp2p.ConnTeardown.ARM64
