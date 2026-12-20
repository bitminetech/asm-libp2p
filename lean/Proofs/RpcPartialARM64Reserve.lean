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


theorem actionArgs (e : Boundary c s)
    (h : At c s t (c.base+592))
    (fit149 : c.a.readWord (c.a.actions+8))
    (val139 : t.mem.read64 (c.a.actions+8) = word c.a.q.first)
    (fit150 : c.a.readWord (c.a.actions+16))
    (val140 : t.mem.read64 (c.a.actions+16) = word c.a.q.count)
    (val144 : t.mem.read64 (c.frame+128) = x) :
    ∃ u, Segment c.base t (actionArgsEvents c) u ∧ At c s u (c.base+644) ∧
      u.mem = (((t.mem.write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) ∧
      u.readReg64 .x0 = c.a.actions ∧
      u.readReg64 .x1 = c.frame+472 := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok148 := (h.frame).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get148 : peek t.mem (c.frame+32) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok149 := (h.frame).read (c.a.actions+8) 8 (e.reads (c.a.actions+8) (.inr fit149))
  have get149 : peek t.mem (c.a.actions+8) = word c.a.q.first := by
    rw [readView]
    exact val139
  have ok150 := (h.frame).read (c.a.actions+16) 8 (e.reads (c.a.actions+16) (.inr fit150))
  have get150 : peek t.mem (c.a.actions+16) = word c.a.q.count := by
    rw [readView]
    exact val140
  have ok153 := (h.frame).write (c.frame+488) 8 (e.writes (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  let m153 := poke t.mem (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))
  have fr153 : Same c s m153 := Same.writeAt e h.frame (.inl ⟨488,by decide,by decide,by decide,rfl⟩) _
  have image153 := loaded e fr153
  have ok154 := (fr153).read (c.frame+128) 8 (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get154 : peek m153 (c.frame+128) = x := by
    rw [readView]
    simp only [m153,writeView]
    rw [savedWord e _ (c.frame+488) (c.frame+128) _ ⟨488,by decide,by decide,by decide,rfl⟩ ⟨128,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val144
  have ok157 := (fr153).write (c.frame+472) 8 (e.writes (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  let m157 := poke m153 (c.frame+472) (((x + 95) &&& (-8)))
  have fr157 : Same c s m157 := Same.writeAt e fr153 (.inl ⟨472,by decide,by decide,by decide,rfl⟩) _
  have image157 := loaded e fr157
  have ok159 := (fr157).write (c.frame+480) 8 (e.writes (c.frame+480) (.inl ⟨480,by decide,by decide,by decide,rfl⟩))
  let m159 := poke m157 (c.frame+480) ((20#64))
  have fr159 : Same c s m159 := Same.writeAt e fr157 (.inl ⟨480,by decide,by decide,by decide,rfl⟩) _
  have image159 := loaded e fr159
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m153,m157,m159] at image align ok148 get148 ok149 get149 ok150 get150 ok153 image153 ok154 get154 ok157 image157 ok159 image159
  let path : List (Fin 206) := [148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160]
  have run : Located c.base t path ∧ trace c.base t path = (actionArgsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159]
  let u := roll c.base t path
  have raw : u.mem = m159 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159]
  have mem : u.mem = (((t.mem.write64 (c.frame+488) (((word c.a.q.first + word c.a.q.count) + c.a.actions))).write64 (c.frame+472) (((x + 95) &&& (-8)))).write64 (c.frame+480) ((20#64))) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 488 (by decide) (by decide) (by decide) (((word c.a.q.first + word c.a.q.count) + c.a.actions))) 472 (by decide) (by decide) (by decide) (((x + 95) &&& (-8)))) 480 (by decide) (by decide) (by decide) ((20#64)))
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr159,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159] using h.keep.1,?_,?_⟩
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
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      actionArgsEvents,m153,m157,m159,
      h.ipAt,h.stack,h.live,image,align,ok148,get148,ok149,get149,ok150,get150,ok153,image153,ok154,get154,ok157,image157,ok159,image159]


theorem firstWords (e : Boundary c s)
    (h : At c s t (c.base+656))
    (val153 : t.mem.read64 (c.frame+488) = c.a.dest)
    (val154 : t.mem.read64 (c.frame+48) = x)
    (fit166 : c.a.editWord (c.a.dest+16))
    (val156 : t.mem.read64 (c.frame+136) = y)
    (fit168 : c.a.editWord (c.a.dest+24))
    (val158 : t.mem.read64 (c.frame+128) = v)
    (fit170 : c.a.editWord (c.a.dest+32)) :
    ∃ u, Segment c.base t (firstWordsEvents c) u ∧ At c s u (c.base+684) ∧
      u.mem = (((t.mem.write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) ∧
      u.readReg64 .x4 = c.a.dest := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok164 := (h.frame).read (c.frame+488) 8 (e.reads (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  have get164 : peek t.mem (c.frame+488) = c.a.dest := by
    rw [readView]
    exact val153
  have ok165 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get165 : peek t.mem (c.frame+48) = x := by
    rw [readView]
    exact val154
  have ok166 := (h.frame).write (c.a.dest+16) 8 (e.writes (c.a.dest+16) (.inr fit166))
  let m166 := poke t.mem (c.a.dest+16) (x)
  have fr166 : Same c s m166 := Same.writeAt e h.frame (.inr fit166) _
  have image166 := loaded e fr166
  have ok167 := (fr166).read (c.frame+136) 8 (e.reads (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  have get167 : peek m166 (c.frame+136) = y := by
    rw [readView]
    simp only [m166,writeView]
    rw [Unchanged.whole (p:=c.frame+136) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨136,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
    exact val156
  have ok168 := (fr166).write (c.a.dest+24) 8 (e.writes (c.a.dest+24) (.inr fit168))
  let m168 := poke m166 (c.a.dest+24) (y)
  have fr168 : Same c s m168 := Same.writeAt e fr166 (.inr fit168) _
  have image168 := loaded e fr168
  have ok169 := (fr168).read (c.frame+128) 8 (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get169 : peek m168 (c.frame+128) = v := by
    rw [readView]
    simp only [m166,m168,writeView]
    rw [Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit168 y hx)))), Unchanged.whole (p:=c.frame+128) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨128,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
    exact val158
  have ok170 := (fr168).write (c.a.dest+32) 8 (e.writes (c.a.dest+32) (.inr fit170))
  let m170 := poke m168 (c.a.dest+32) (v)
  have fr170 : Same c s m170 := Same.writeAt e fr168 (.inr fit170) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m166,m168,m170] at image align ok164 get164 ok165 get165 ok166 image166 ok167 get167 ok168 image168 ok169 get169 ok170
  let path : List (Fin 206) := [164, 165, 166, 167, 168, 169, 170]
  have run : Located c.base t path ∧ trace c.base t path = (firstWordsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170]
  let u := roll c.base t path
  have raw : u.mem = m170 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170]
  have mem : u.mem = (((t.mem.write64 (c.a.dest+16) (x)).write64 (c.a.dest+24) (y)).write64 (c.a.dest+32) (v)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+32) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit170 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+24) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit168 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+16) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit166 y hx))))]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr170,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170] using h.keep.1,?_,?_⟩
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
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      firstWordsEvents,m166,m168,m170,
      h.ipAt,h.stack,h.live,image,align,ok164,get164,ok165,get165,ok166,image166,ok167,get167,ok168,image168,ok169,get169,ok170]


theorem groupWords (e : Boundary c s)
    (h : At c s t (c.base+684))
    (in4 : t.readReg64 .x4 = c.a.dest)
    (val160 : t.mem.read64 (c.frame+72) = x)
    (fit172 : c.a.editWord (c.a.dest+40))
    (val162 : t.mem.read64 (c.frame+80) = y)
    (fit174 : c.a.editWord (c.a.dest+48))
    (val164 : t.mem.read64 (c.frame+112) = v)
    (fit176 : c.a.editWord (c.a.dest+64)) :
    ∃ u, Segment c.base t (groupWordsEvents c) u ∧ At c s u (c.base+708) ∧
      u.mem = (((t.mem.write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) ∧
      u.readReg64 .x4 = c.a.dest ∧
      u.readReg64 .x6 = v := by
  have image := loaded e h.frame
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have ok171 := (h.frame).read (c.frame+72) 8 (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get171 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val160
  have ok172 := (h.frame).write (c.a.dest+40) 8 (e.writes (c.a.dest+40) (.inr fit172))
  let m172 := poke t.mem (c.a.dest+40) (x)
  have fr172 : Same c s m172 := Same.writeAt e h.frame (.inr fit172) _
  have image172 := loaded e fr172
  have ok173 := (fr172).read (c.frame+80) 8 (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get173 : peek m172 (c.frame+80) = y := by
    rw [readView]
    simp only [m172,writeView]
    rw [Unchanged.whole (p:=c.frame+80) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨80,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit172 y hx))))]
    exact val162
  have ok174 := (fr172).write (c.a.dest+48) 8 (e.writes (c.a.dest+48) (.inr fit174))
  let m174 := poke m172 (c.a.dest+48) (y)
  have fr174 : Same c s m174 := Same.writeAt e fr172 (.inr fit174) _
  have image174 := loaded e fr174
  have ok175 := (fr174).read (c.frame+112) 8 (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get175 : peek m174 (c.frame+112) = v := by
    rw [readView]
    simp only [m172,m174,writeView]
    rw [Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit174 y hx)))), Unchanged.whole (p:=c.frame+112) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨112,by decide,by decide,by decide,rfl⟩ y hy) (Args.writesData (fit172 y hx))))]
    exact val164
  have ok176 := (fr174).write (c.a.dest+64) 8 (e.writes (c.a.dest+64) (.inr fit176))
  let m176 := poke m174 (c.a.dest+64) (v)
  have fr176 : Same c s m176 := Same.writeAt e fr174 (.inr fit176) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m172,m174,m176] at image align in4 ok171 get171 ok172 image172 ok173 get173 ok174 image174 ok175 get175 ok176
  let path : List (Fin 206) := [171, 172, 173, 174, 175, 176]
  have run : Located c.base t path ∧ trace c.base t path = (groupWordsEvents c) := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176]
  let u := roll c.base t path
  have raw : u.mem = m176 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176]
  have mem : u.mem = (((t.mem.write64 (c.a.dest+40) (x)).write64 (c.a.dest+48) (y)).write64 (c.a.dest+64) (v)) := by
    rw [raw]
    rfl
  have saved : Slots c s u.mem := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+64) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit176 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit174 y hx)))),
        Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.dest+40) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (fit172 y hx))))]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [raw]; exact fr176,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176] using h.keep.1,?_,?_⟩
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
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      groupWordsEvents,m172,m174,m176,
      h.ipAt,h.stack,h.live,image,align,in4,ok171,get171,ok172,image172,ok173,get173,ok174,image174,ok175,get175,ok176]


end Libp2p.RpcPartial.ARM64
