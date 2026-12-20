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


theorem sizeBytes (e : Boundary rights c s)
    (h : At c s t (c.base+199))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (fit1440 : ∀ y, covers (c.a.connection+1440) 8 y → covers c.a.state c.a.extent y)
    (val42 : (view t.mem).read64 (c.a.connection+1440) = c.a.q.second)
    (val61 : (view t.mem).read64 (c.frame+104) = kind c.a.q) :
    ∃ u, Segment rights c.base t (sizeBytesEvents c) u ∧ At c s u (c.base+289) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)) ∧
      u.regs.r10 = kind c.a.q := by
  have image := loaded e h.frame
  have ok44 := (e.reads (c.a.connection+1440) (.inr (.inl (.stateWord fit1440))))
  have get44 : peek t.mem (c.a.connection+1440) = c.a.q.second := by
    rw [readView]
    exact val42
  have ok62 := (e.writes (c.frame+40) (.inl ⟨40,by decide,by decide,by decide,rfl⟩))
  let m62 := poke t.mem (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))
  have fr62 : Same c s m62 := Same.writeAt e h.frame (.inl ⟨40,by decide,by decide,by decide,rfl⟩) _
  have image62 := loaded e fr62
  have ok63 := (e.reads (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  have get63 : peek m62 (c.frame+104) = kind c.a.q := by
    rw [readView]
    simp only [m62,writeView]
    rw [savedWord e _ (c.frame+40) (c.frame+104) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨104,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val61
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m62] at image in0 in4 ok44 get44 ok62 image62 ok63 get63
  let path : List (Fin 262) := [44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
  have run : Located c.base t path ∧ trace t path = (sizeBytesEvents c) ∧ (∀ o ∈ (sizeBytesEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeBytesEvents,m62,
      h.ipAt,h.stack,h.live,image,in0,in4,ok44,get44,ok62,image62,ok63,get63]
  let u := roll t path
  have raw : u.mem = m62 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeBytesEvents,m62,
      h.ipAt,h.stack,h.live,image,in0,in4,ok44,get44,ok62,image62,ok63,get63]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+40) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255)))) := by
    rw [raw]
    simp only [m62,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 40 (by decide) (by decide) (by decide) ((((((((c.a.q.second &&& 255) <<< 8) ||| ((c.a.q.second >>> 8) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 16) &&& 255)) <<< 8) ||| ((c.a.q.second >>> 24) &&& 255))))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr62,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeBytesEvents,m62,
      h.ipAt,h.stack,h.live,image,in0,in4,ok44,get44,ok62,image62,ok63,get63]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeBytesEvents,m62,
      h.ipAt,h.stack,h.live,image,in0,in4,ok44,get44,ok62,image62,ok63,get63] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sizeBytesEvents,m62,
      h.ipAt,h.stack,h.live,image,in0,in4,ok44,get44,ok62,image62,ok63,get63]


theorem fetchID (e : Boundary rights c s)
    (h : At c s t (c.base+309))
    (in0 : t.regs.rdi = c.a.state)
    (val64 : (view t.mem).read64 (c.frame+72) = wire c.a.q) :
    ∃ u, Segment rights c.base t (fetchIDEvents c) u ∧ At c s u (c.base+314) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r9 = wire c.a.q := by
  have image := loaded e h.frame
  have ok68 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get68 : peek t.mem (c.frame+72) = wire c.a.q := by
    rw [readView]
    exact val64
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok68 get68
  let path : List (Fin 262) := [68]
  have run : Located c.base t path ∧ trace t path = (fetchIDEvents c) ∧ (∀ o ∈ (fetchIDEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fetchIDEvents,
      h.ipAt,h.stack,h.live,image,in0,ok68,get68]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fetchIDEvents,
      h.ipAt,h.stack,h.live,image,in0,ok68,get68]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fetchIDEvents,
      h.ipAt,h.stack,h.live,image,in0,ok68,get68]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fetchIDEvents,
      h.ipAt,h.stack,h.live,image,in0,ok68,get68] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fetchIDEvents,
      h.ipAt,h.stack,h.live,image,in0,ok68,get68]


theorem chooseArgs (e : Boundary rights c s)
    (h : At c s t (c.base+324))
    (in0 : t.regs.rdi = c.a.state)
    (val66 : (view t.mem).read64 (c.frame+48) = word (offset c.a.q))
    (val68 : (view t.mem).read64 (c.frame+112) = flags c.a.q) :
    ∃ u, Segment rights c.base t (chooseArgsEvents c) u ∧ At c s u (c.base+368) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) (word (offset c.a.q))).write64 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+64 ∧
      u.regs.rdx = c.frame+88 := by
  have image := loaded e h.frame
  have ok71 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get71 : peek t.mem (c.frame+48) = word (offset c.a.q) := by
    rw [readView]
    exact val66
  have ok72 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m72 := poke t.mem (c.frame+64) (word (offset c.a.q))
  have fr72 : Same c s m72 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image72 := loaded e fr72
  have ok73 := (e.reads (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  have get73 : peek m72 (c.frame+112) = flags c.a.q := by
    rw [readView]
    simp only [m72,writeView]
    rw [savedWord e _ (c.frame+64) (c.frame+112) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨112,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val68
  have ok77 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m77 := poke m72 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))
  have fr77 : Same c s m77 := Same.writeAt e fr72 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image77 := loaded e fr77
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m72,m77] at image in0 ok71 get71 ok72 image72 ok73 get73 ok77 image77
  let path : List (Fin 262) := [71, 72, 73, 74, 75, 76, 77, 78, 79]
  have run : Located c.base t path ∧ trace t path = (chooseArgsEvents c) ∧ (∀ o ∈ (chooseArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      chooseArgsEvents,m72,m77,
      h.ipAt,h.stack,h.live,image,in0,ok71,get71,ok72,image72,ok73,get73,ok77,image77]
  let u := roll t path
  have raw : u.mem = m77 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      chooseArgsEvents,m72,m77,
      h.ipAt,h.stack,h.live,image,in0,ok71,get71,ok72,image72,ok73,get73,ok77,image77]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) (word (offset c.a.q))).write64 (c.frame+80) (((1#64) - (flags c.a.q &&& 1)))) := by
    rw [raw]
    simp only [m72,m77,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) (word (offset c.a.q))) 80 (by decide) (by decide) (by decide) (((1#64) - (flags c.a.q &&& 1))))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr77,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      chooseArgsEvents,m72,m77,
      h.ipAt,h.stack,h.live,image,in0,ok71,get71,ok72,image72,ok73,get73,ok77,image77]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      chooseArgsEvents,m72,m77,
      h.ipAt,h.stack,h.live,image,in0,ok71,get71,ok72,image72,ok73,get73,ok77,image77] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      chooseArgsEvents,m72,m77,
      h.ipAt,h.stack,h.live,image,in0,ok71,get71,ok72,image72,ok73,get73,ok77,image77]


end Libp2p.YamuxFrame.X86_64
