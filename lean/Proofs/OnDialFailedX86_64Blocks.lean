import Models.OnDialFailedX86_64Events
import Proofs.OnDialFailedX86_64Scratch

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem searchArgs (e : Boundary rights c s)
    (h : At c s t (c.base+19))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input) :
    ∃ u, Segment rights c.base t (searchArgsEvents c) u ∧ At c s u (c.base+24) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.rdx = c.frame+48 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1
  let path : List (Fin 33) := [4]
  have run : Located c.base t path ∧ trace t path = (searchArgsEvents c) ∧ (∀ o ∈ (searchArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,in1] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      searchArgsEvents,
      h.ipAt,h.stack,h.live,image,in0,in1]


theorem loadOffset (e : Boundary rights c s)
    (h : At c s t (c.base+29))
    (val5 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (loadOffsetEvents c) u ∧ At c s u (c.base+34) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = word (offset c.a.q) := by
  have image := loaded e h.frame
  have ok6 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get6 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val5
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok6 get6
  let path : List (Fin 33) := [6]
  have run : Located c.base t path ∧ trace t path = (loadOffsetEvents c) ∧ (∀ o ∈ (loadOffsetEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadOffsetEvents,
      h.ipAt,h.stack,h.live,image,ok6,get6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadOffsetEvents,
      h.ipAt,h.stack,h.live,image,ok6,get6]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadOffsetEvents,
      h.ipAt,h.stack,h.live,image,ok6,get6]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadOffsetEvents,
      h.ipAt,h.stack,h.live,image,ok6,get6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      loadOffsetEvents,
      h.ipAt,h.stack,h.live,image,ok6,get6]


theorem connection (e : Boundary rights c s)
    (h : At c s t (c.base+40))
    (in4 : t.regs.r8 = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (connectionEvents c) u ∧ At c s u (c.base+48) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok9 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get9 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok9 get9
  let path : List (Fin 33) := [9, 10]
  have run : Located c.base t path ∧ trace t path = (connectionEvents c) ∧ (∀ o ∈ (connectionEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      connectionEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok9,get9]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      connectionEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok9,get9]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      connectionEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok9,get9]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      connectionEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok9,get9] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      connectionEvents,addr,
      h.ipAt,h.stack,h.live,image,in4,ok9,get9]


theorem flagWord (e : Boundary rights c s) (hit : offset c.a.q ≠ 0)
    (h : At c s t (c.base+48))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (val9 : (view t.mem).read64 (c.a.connection+8) = x) :
    ∃ u, Segment rights c.base t (flagWordEvents c) u ∧ At c s u (c.base+59) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r10 = (x &&& 1024) := by
  have image := loaded e h.frame
  have ok11 := (e.reads (c.a.connection+8) (.inr (.inl (.flags hit))))
  have get11 : peek t.mem (c.a.connection+8) = x := by
    rw [readView]
    exact val9
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in4 ok11 get11
  let path : List (Fin 33) := [11, 12]
  have run : Located c.base t path ∧ trace t path = (flagWordEvents c) ∧ (∀ o ∈ (flagWordEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagWordEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok11,get11]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagWordEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok11,get11]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagWordEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok11,get11]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagWordEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok11,get11] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      flagWordEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok11,get11]


theorem header (e : Boundary rights c s) (hit : offset c.a.q ≠ 0)
    (h : At c s t (c.base+65))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (val12 : (view t.mem).read64 (c.a.connection) = x) :
    ∃ u, Segment rights c.base t (headerEvents c) u ∧ At c s u (c.base+72) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r9 = (x >>> 32) := by
  have image := loaded e h.frame
  have ok15 := (e.reads (c.a.connection) (.inr (.inl (.header hit))))
  have get15 : peek t.mem (c.a.connection) = x := by
    rw [readView]
    exact val12
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in4 ok15 get15
  let path : List (Fin 33) := [15, 16]
  have run : Located c.base t path ∧ trace t path = (headerEvents c) ∧ (∀ o ∈ (headerEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      headerEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok15,get15]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      headerEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok15,get15]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      headerEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok15,get15]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      headerEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok15,get15] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      headerEvents,
      h.ipAt,h.stack,h.live,image,in0,in4,ok15,get15]


theorem teardownArgs (e : Boundary rights c s)
    (h : At c s t (c.base+84))
    (in0 : t.regs.rdi = c.a.state) :
    ∃ u, Segment rights c.base t (teardownArgsEvents c) u ∧ At c s u (c.base+111) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+40) ((1#64))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+40 ∧
      u.regs.rdx = c.a.actions ∧
      u.regs.rcx = c.a.now := by
  have image := loaded e h.frame
  have ok22 := (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  let m22 := poke t.mem (c.frame+40) ((1#64))
  have fr22 : Same c s m22 := Same.writeAt e h.frame (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  have image22 := loaded e fr22
  have ok24 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get24 : peek m22 (c.frame+24) = c.a.actions := by
    rw [readView]
    simp only [m22,writeView]
    rw [savedWord e _ (c.frame+40) (c.frame+24) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨24,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.actions
  have ok25 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get25 : peek m22 (c.frame+32) = c.a.now := by
    rw [readView]
    simp only [m22,writeView]
    rw [savedWord e _ (c.frame+40) (c.frame+32) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨32,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.time
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m22] at image in0 ok22 image22 ok24 get24 ok25 get25
  let path : List (Fin 33) := [21, 22, 23, 24, 25]
  have run : Located c.base t path ∧ trace t path = (teardownArgsEvents c) ∧ (∀ o ∈ (teardownArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownArgsEvents,m22,
      h.ipAt,h.stack,h.live,image,in0,ok22,image22,ok24,get24,ok25,get25]
  let u := roll t path
  have raw : u.mem = m22 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownArgsEvents,m22,
      h.ipAt,h.stack,h.live,image,in0,ok22,image22,ok24,get24,ok25,get25]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+40) ((1#64))) := by
    rw [raw]
    simp only [m22,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 40 (by decide) (by decide) (by decide) ((1#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr22,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownArgsEvents,m22,
      h.ipAt,h.stack,h.live,image,in0,ok22,image22,ok24,get24,ok25,get25]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownArgsEvents,m22,
      h.ipAt,h.stack,h.live,image,in0,ok22,image22,ok24,get24,ok25,get25] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      teardownArgsEvents,m22,
      h.ipAt,h.stack,h.live,image,in0,ok22,image22,ok24,get24,ok25,get25]


theorem releaseArgs (e : Boundary rights c s)
    (h : At c s t (c.base+116)) :
    ∃ u, Segment rights c.base t (releaseArgsEvents c) u ∧ At c s u (c.base+126) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+48 := by
  have image := loaded e h.frame
  have ok27 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get27 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok27 get27
  let path : List (Fin 33) := [27, 28]
  have run : Located c.base t path ∧ trace t path = (releaseArgsEvents c) ∧ (∀ o ∈ (releaseArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,
      h.ipAt,h.stack,h.live,image,ok27,get27]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,
      h.ipAt,h.stack,h.live,image,ok27,get27]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,
      h.ipAt,h.stack,h.live,image,ok27,get27]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,
      h.ipAt,h.stack,h.live,image,ok27,get27] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      releaseArgsEvents,
      h.ipAt,h.stack,h.live,image,ok27,get27]


end Libp2p.OnDialFailed.X86_64
