import Models.YamuxFrameX86_64Events
import Proofs.YamuxFrameX86_64Scratch

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem testSyn (e : Boundary rights c s)
    (h : At c s t (c.base+1048))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (val205 : (view t.mem).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment rights c.base t (testSynEvents c) u ∧ At c s u (c.base+1057) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = amount c.a.q ∧
      u.regs.r10 = (flags c.a.q &&& 1) := by
  have image := loaded e h.frame
  have ok213 := (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get213 : peek t.mem (c.frame+112) = flags c.a.q := by
    rw [readView]
    exact val205
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 ok213 get213
  let path : List (Fin 262) := [213, 214]
  have run : Located c.base t path ∧ trace t path = (testSynEvents c) ∧ (∀ o ∈ (testSynEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      testSynEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok213,get213]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      testSynEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok213,get213]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      testSynEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok213,get213]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      testSynEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok213,get213] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      testSynEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok213,get213]


theorem getCount (e : Boundary rights c s)
    (h : At c s t (c.base+1067))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (fit1496 : ∀ y, covers (c.a.connection+1496) 8 y → covers c.a.state c.a.extent y)
    (val208 : (view t.mem).read64 (c.a.connection+1496) = c.a.q.count) :
    ∃ u, Segment rights c.base t (getCountEvents c) u ∧ At c s u (c.base+1074) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = amount c.a.q ∧
      u.regs.r10 = c.a.q.count := by
  have image := loaded e h.frame
  have ok217 := (e.reads (c.a.connection+1496) (.inr (.inl (.stateWord fit1496))))
  have get217 : peek t.mem (c.a.connection+1496) = c.a.q.count := by
    rw [readView]
    exact val208
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 ok217 get217
  let path : List (Fin 262) := [217]
  have run : Located c.base t path ∧ trace t path = (getCountEvents c) ∧ (∀ o ∈ (getCountEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getCountEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok217,get217]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getCountEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok217,get217]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getCountEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok217,get217]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getCountEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok217,get217] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getCountEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,ok217,get217]


theorem ping0 (e : Boundary rights c s)
    (h : At c s t (c.base+1096))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (in6 : t.regs.r10 = c.a.q.count)
    (fit1504 : ∀ y, covers (c.a.connection+1504) 8 y → covers c.a.state c.a.extent y)
    (val212 : (view t.mem).read64 (c.a.connection+1504) = c.a.q.low) :
    ∃ u, Segment rights c.base t (ping0Events c) u ∧ At c s u (c.base+1121) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = c.a.q.count := by
  have image := loaded e h.frame
  have ok224 := (e.reads (c.a.connection+1504) (.inr (.inl (.stateWord fit1504))))
  have get224 : peek t.mem (c.a.connection+1504) = c.a.q.low := by
    rw [readView]
    exact val212
  have ok228 := (e.writes (c.a.connection+1504) (.inr (.field (i:=1504) (by decide))))
  let m228 := poke t.mem (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))
  have fr228 : Same c s m228 := Same.writeAt e h.frame (.inr (.field (i:=1504) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m228] at image in4 in5 in6 ok224 get224 ok228
  let path : List (Fin 262) := [224, 225, 226, 227, 228]
  have run : Located c.base t path ∧ trace t path = (ping0Events c) ∧ (∀ o ∈ (ping0Events c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping0Events,m228,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok224,get224,ok228]
  let u := roll t path
  have raw : u.mem = m228 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping0Events,m228,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok224,get224,ok228]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1504) ((((c.a.q.low >>> 32) <<< 32) ||| amount c.a.q))) := by
    rw [raw]
    simp only [m228,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1504) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1504) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr228,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping0Events,m228,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok224,get224,ok228]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping0Events,m228,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok224,get224,ok228] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping0Events,m228,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok224,get224,ok228]


theorem ping1 (e : Boundary rights c s)
    (h : At c s t (c.base+1123))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (in6 : t.regs.r10 = c.a.q.count)
    (fit1504 : ∀ y, covers (c.a.connection+1504) 8 y → covers c.a.state c.a.extent y)
    (val219 : (view t.mem).read64 (c.a.connection+1504) = c.a.q.low) :
    ∃ u, Segment rights c.base t (ping1Events c) u ∧ At c s u (c.base+1152) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = c.a.q.count := by
  have image := loaded e h.frame
  have ok230 := (e.reads (c.a.connection+1504) (.inr (.inl (.stateWord fit1504))))
  have get230 : peek t.mem (c.a.connection+1504) = c.a.q.low := by
    rw [readView]
    exact val219
  have ok235 := (e.writes (c.a.connection+1504) (.inr (.field (i:=1504) (by decide))))
  let m235 := poke t.mem (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  have fr235 : Same c s m235 := Same.writeAt e h.frame (.inr (.field (i:=1504) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m235] at image in4 in5 in6 ok230 get230 ok235
  let path : List (Fin 262) := [230, 231, 232, 233, 234, 235]
  have run : Located c.base t path ∧ trace t path = (ping1Events c) ∧ (∀ o ∈ (ping1Events c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping1Events,m235,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok230,get230,ok235]
  let u := roll t path
  have raw : u.mem = m235 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping1Events,m235,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok230,get230,ok235]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1504) ((((c.a.q.low <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) := by
    rw [raw]
    simp only [m235,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1504) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1504) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr235,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping1Events,m235,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok230,get230,ok235]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping1Events,m235,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok230,get230,ok235] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping1Events,m235,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok230,get230,ok235]


theorem ping2 (e : Boundary rights c s)
    (h : At c s t (c.base+1160))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (in6 : t.regs.r10 = c.a.q.count)
    (fit1512 : ∀ y, covers (c.a.connection+1512) 8 y → covers c.a.state c.a.extent y)
    (val228 : (view t.mem).read64 (c.a.connection+1512) = c.a.q.high) :
    ∃ u, Segment rights c.base t (ping2Events c) u ∧ At c s u (c.base+1185) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = c.a.q.count := by
  have image := loaded e h.frame
  have ok239 := (e.reads (c.a.connection+1512) (.inr (.inl (.stateWord fit1512))))
  have get239 : peek t.mem (c.a.connection+1512) = c.a.q.high := by
    rw [readView]
    exact val228
  have ok243 := (e.writes (c.a.connection+1512) (.inr (.field (i:=1512) (by decide))))
  let m243 := poke t.mem (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))
  have fr243 : Same c s m243 := Same.writeAt e h.frame (.inr (.field (i:=1512) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m243] at image in4 in5 in6 ok239 get239 ok243
  let path : List (Fin 262) := [239, 240, 241, 242, 243]
  have run : Located c.base t path ∧ trace t path = (ping2Events c) ∧ (∀ o ∈ (ping2Events c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping2Events,m243,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok239,get239,ok243]
  let u := roll t path
  have raw : u.mem = m243 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping2Events,m243,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok239,get239,ok243]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1512) ((((c.a.q.high >>> 32) <<< 32) ||| amount c.a.q))) := by
    rw [raw]
    simp only [m243,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1512) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1512) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr243,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping2Events,m243,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok239,get239,ok243]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping2Events,m243,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok239,get239,ok243] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping2Events,m243,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok239,get239,ok243]


theorem ping3 (e : Boundary rights c s)
    (h : At c s t (c.base+1187))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = amount c.a.q)
    (in6 : t.regs.r10 = c.a.q.count)
    (fit1512 : ∀ y, covers (c.a.connection+1512) 8 y → covers c.a.state c.a.extent y)
    (val235 : (view t.mem).read64 (c.a.connection+1512) = c.a.q.high) :
    ∃ u, Segment rights c.base t (ping3Events c) u ∧ At c s u (c.base+1216) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = c.a.q.count := by
  have image := loaded e h.frame
  have ok245 := (e.reads (c.a.connection+1512) (.inr (.inl (.stateWord fit1512))))
  have get245 : peek t.mem (c.a.connection+1512) = c.a.q.high := by
    rw [readView]
    exact val235
  have ok250 := (e.writes (c.a.connection+1512) (.inr (.field (i:=1512) (by decide))))
  let m250 := poke t.mem (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))
  have fr250 : Same c s m250 := Same.writeAt e h.frame (.inr (.field (i:=1512) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m250] at image in4 in5 in6 ok245 get245 ok250
  let path : List (Fin 262) := [245, 246, 247, 248, 249, 250]
  have run : Located c.base t path ∧ trace t path = (ping3Events c) ∧ (∀ o ∈ (ping3Events c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping3Events,m250,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok245,get245,ok250]
  let u := roll t path
  have raw : u.mem = m250 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping3Events,m250,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok245,get245,ok250]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1512) ((((c.a.q.high <<< 32) >>> 32) ||| (amount c.a.q <<< 32)))) := by
    rw [raw]
    simp only [m250,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1512) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1512) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr250,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping3Events,m250,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok245,get245,ok250]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping3Events,m250,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok245,get245,ok250] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      ping3Events,m250,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok245,get245,ok250]


theorem bumpCount (e : Boundary rights c s)
    (h : At c s t (c.base+1216))
    (in4 : t.regs.r8 = c.a.connection)
    (in6 : t.regs.r10 = c.a.q.count) :
    ∃ u, Segment rights c.base t (bumpCountEvents c) u ∧ At c s u (c.base+1227) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection+1496) ((c.a.q.count + 1))) := by
  have image := loaded e h.frame
  have ok252 := (e.writes (c.a.connection+1496) (.inr (.field (i:=1496) (by decide))))
  let m252 := poke t.mem (c.a.connection+1496) ((c.a.q.count + 1))
  have fr252 : Same c s m252 := Same.writeAt e h.frame (.inr (.field (i:=1496) (by decide))) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m252] at image in4 in6 ok252
  let path : List (Fin 262) := [251, 252]
  have run : Located c.base t path ∧ trace t path = (bumpCountEvents c) ∧ (∀ o ∈ (bumpCountEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bumpCountEvents,m252,
      h.ipAt,h.stack,h.live,image,in4,in6,ok252]
  let u := roll t path
  have raw : u.mem = m252 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bumpCountEvents,m252,
      h.ipAt,h.stack,h.live,image,in4,in6,ok252]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection+1496) ((c.a.q.count + 1))) := by
    rw [raw]
    simp only [m252,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    rw [Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection+1496) (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy) (Args.writesData (Args.edit e.geometry (.field (i:=1496) (by decide)) hx))))]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr252,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bumpCountEvents,m252,
      h.ipAt,h.stack,h.live,image,in4,in6,ok252]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bumpCountEvents,m252,
      h.ipAt,h.stack,h.live,image,in4,in6,ok252] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      bumpCountEvents,m252,
      h.ipAt,h.stack,h.live,image,in4,in6,ok252]


end Libp2p.YamuxFrame.X86_64
