import Models.RpcMsgX86_64Events
import Proofs.RpcMsgX86_64Scratch

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem getSize (e : Boundary rights c s)
    (h : At c s t (c.base+380))
    (val70 : (view t.mem).read64 (c.frame+128) = x) :
    ∃ u, Segment rights c.base t (getSizeEvents c) u ∧ At c s u (c.base+388) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok74 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get74 : peek t.mem (c.frame+128) = x := by
    rw [readView]
    exact val70
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok74 get74
  let path : List (Fin 250) := [74]
  have run : Located c.base t path ∧ trace t path = (getSizeEvents c) ∧ (∀ o ∈ (getSizeEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSizeEvents,
      h.ipAt,h.stack,h.live,image,ok74,get74]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSizeEvents,
      h.ipAt,h.stack,h.live,image,ok74,get74]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSizeEvents,
      h.ipAt,h.stack,h.live,image,ok74,get74]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSizeEvents,
      h.ipAt,h.stack,h.live,image,ok74,get74] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSizeEvents,
      h.ipAt,h.stack,h.live,image,ok74,get74]


theorem startTopic (e : Boundary rights c s)
    (h : At c s t (c.base+411))
    (in6 : t.regs.r10 = x)
    (val74 : (view t.mem).read64 (c.frame+120) = y) :
    ∃ u, Segment rights c.base t (startTopicEvents c) u ∧ At c s u (c.base+440) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+192) (x)) ∧
      u.regs.r8 = (c.a.state + y) ∧
      u.regs.r9 = c.frame+208 ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok79 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get79 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok80 := (e.reads (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  have get80 : peek t.mem (c.frame+120) = y := by
    rw [readView]
    exact val74
  have ok83 := (e.writes (c.frame+192) (.inl ⟨192,by decide,by decide,by decide,rfl⟩))
  let m83 := poke t.mem (c.frame+192) (x)
  have fr83 : Same c s m83 := Same.writeAt e h.frame (.inl ⟨192,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m83] at image in6 ok79 get79 ok80 get80 ok83
  let path : List (Fin 250) := [79, 80, 81, 82, 83]
  have run : Located c.base t path ∧ trace t path = (startTopicEvents c) ∧ (∀ o ∈ (startTopicEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startTopicEvents,m83,
      h.ipAt,h.stack,h.live,image,in6,ok79,get79,ok80,get80,ok83]
  let u := roll t path
  have raw : u.mem = m83 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startTopicEvents,m83,
      h.ipAt,h.stack,h.live,image,in6,ok79,get79,ok80,get80,ok83]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+192) (x)) := by
    rw [raw]
    simp only [m83,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 192 (by decide) (by decide) (by decide) (x))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr83,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startTopicEvents,m83,
      h.ipAt,h.stack,h.live,image,in6,ok79,get79,ok80,get80,ok83]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startTopicEvents,m83,
      h.ipAt,h.stack,h.live,image,in6,ok79,get79,ok80,get80,ok83] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startTopicEvents,m83,
      h.ipAt,h.stack,h.live,image,in6,ok79,get79,ok80,get80,ok83]


theorem hashArgs (e : Boundary rights c s)
    (h : At c s t (c.base+465)) :
    ∃ u, Segment rights c.base t (hashArgsEvents c) u ∧ At c s u (c.base+489) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.frame+208 ∧
      u.regs.rsi = c.frame+192 ∧
      u.regs.rdx = c.frame+200 := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image
  let path : List (Fin 250) := [91, 92, 93]
  have run : Located c.base t path ∧ trace t path = (hashArgsEvents c) ∧ (∀ o ∈ (hashArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      hashArgsEvents,
      h.ipAt,h.stack,h.live,image]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      hashArgsEvents,
      h.ipAt,h.stack,h.live,image]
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
      hashArgsEvents,
      h.ipAt,h.stack,h.live,image]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      hashArgsEvents,
      h.ipAt,h.stack,h.live,image] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      hashArgsEvents,
      h.ipAt,h.stack,h.live,image]


theorem findArgs (e : Boundary rights c s)
    (h : At c s t (c.base+494)) :
    ∃ u, Segment rights c.base t (findArgsEvents c) u ∧ At c s u (c.base+515) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+192 ∧
      u.regs.rdx = c.frame+464 := by
  have image := loaded e h.frame
  have ok95 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get95 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok95 get95
  let path : List (Fin 250) := [95, 96, 97]
  have run : Located c.base t path ∧ trace t path = (findArgsEvents c) ∧ (∀ o ∈ (findArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok95,get95]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok95,get95]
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
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok95,get95]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok95,get95] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      findArgsEvents,
      h.ipAt,h.stack,h.live,image,ok95,get95]


theorem getIndex (e : Boundary rights c s)
    (h : At c s t (c.base+520))
    (val93 : (view t.mem).read64 (c.frame+464) = x) :
    ∃ u, Segment rights c.base t (getIndexEvents c) u ∧ At c s u (c.base+528) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok99 := (e.reads (c.frame+464) (.inl ⟨464,by decide,by decide,by decide,rfl⟩))
  have get99 : peek t.mem (c.frame+464) = x := by
    rw [readView]
    exact val93
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok99 get99
  let path : List (Fin 250) := [99]
  have run : Located c.base t path ∧ trace t path = (getIndexEvents c) ∧ (∀ o ∈ (getIndexEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIndexEvents,
      h.ipAt,h.stack,h.live,image,ok99,get99]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIndexEvents,
      h.ipAt,h.stack,h.live,image,ok99,get99]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIndexEvents,
      h.ipAt,h.stack,h.live,image,ok99,get99]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIndexEvents,
      h.ipAt,h.stack,h.live,image,ok99,get99] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getIndexEvents,
      h.ipAt,h.stack,h.live,image,ok99,get99]


end Libp2p.RpcMsg.X86_64
