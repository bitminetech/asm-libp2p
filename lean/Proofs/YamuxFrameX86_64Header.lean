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


theorem versionByte (e : Boundary rights c s)
    (h : At c s t (c.base+27))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (val4 : (view t.mem).read64 (c.a.input) = word (offset c.a.q))
    (fit1432 : ∀ y, covers (c.a.connection+1432) 8 y → covers c.a.state c.a.extent y)
    (val7 : (view t.mem).read64 (c.a.connection+1432) = c.a.q.first) :
    ∃ u, Segment rights c.base t (versionByteEvents c) u ∧ At c s u (c.base+55) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+48) (word (offset c.a.q))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (c.a.q.first &&& 255) ∧
      u.regs.r11 = c.a.q.first := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok5 := (e.reads (c.a.input) (.inr (.inl .selected)))
  have get5 : peek t.mem (c.a.input) = word (offset c.a.q) := by
    rw [readView]
    exact val4
  have ok6 := (e.writes (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  let m6 := poke t.mem (c.frame+48) (word (offset c.a.q))
  have fr6 : Same c s m6 := Same.writeAt e h.frame (.inl ⟨48,by decide,by decide,by decide,rfl⟩) _
  have image6 := loaded e fr6
  have ok8 := (e.reads (c.a.connection+1432) (.inr (.inl (.stateWord fit1432))))
  have get8 : peek m6 (c.a.connection+1432) = c.a.q.first := by
    rw [readView]
    simp only [m6,writeView]
    rw [Unchanged.whole (p:=c.a.connection+1432) (keepStore _ _ (p:=c.frame+48) (fun y hx hy => e.stackApart y (e.slot _ ⟨48,by decide,by decide,by decide,rfl⟩ y hx) (Args.readable e.geometry (.stateWord fit1432) hy)))]
    exact val7
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m6] at image in0 in1 ok5 get5 ok6 image6 ok8 get8
  let path : List (Fin 262) := [5, 6, 7, 8, 9, 10]
  have run : Located c.base t path ∧ trace t path = (versionByteEvents c) ∧ (∀ o ∈ (versionByteEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      versionByteEvents,m6,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok8,get8]
  let u := roll t path
  have raw : u.mem = m6 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      versionByteEvents,m6,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok8,get8]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+48) (word (offset c.a.q))) := by
    rw [raw]
    simp only [m6,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 48 (by decide) (by decide) (by decide) (word (offset c.a.q)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr6,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      versionByteEvents,m6,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok8,get8]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      versionByteEvents,m6,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok8,get8] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      versionByteEvents,m6,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,ok5,get5,ok6,image6,ok8,get8]


theorem typeFlags (e : Boundary rights c s)
    (h : At c s t (c.base+65))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (in7 : t.regs.r11 = c.a.q.first) :
    ∃ u, Segment rights c.base t (typeFlagsEvents c) u ∧ At c s u (c.base+124) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+104) (((c.a.q.first >>> 8) &&& 255))).write64 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r11 = c.a.q.first := by
  have image := loaded e h.frame
  have ok16 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m16 := poke t.mem (c.frame+104) (((c.a.q.first >>> 8) &&& 255))
  have fr16 : Same c s m16 := Same.writeAt e h.frame (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image16 := loaded e fr16
  have ok25 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m25 := poke m16 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))
  have fr25 : Same c s m25 := Same.writeAt e fr16 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m16,m25] at image in0 in4 in7 ok16 image16 ok25
  let path : List (Fin 262) := [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
  have run : Located c.base t path ∧ trace t path = (typeFlagsEvents c) ∧ (∀ o ∈ (typeFlagsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      typeFlagsEvents,m16,m25,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok16,image16,ok25]
  let u := roll t path
  have raw : u.mem = m25 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      typeFlagsEvents,m16,m25,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok16,image16,ok25]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+104) (((c.a.q.first >>> 8) &&& 255))).write64 (c.frame+112) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255)))) := by
    rw [raw]
    simp only [m16,m25,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 104 (by decide) (by decide) (by decide) (((c.a.q.first >>> 8) &&& 255))) 112 (by decide) (by decide) (by decide) (((((c.a.q.first >>> 16) &&& 255) <<< 8) ||| ((c.a.q.first >>> 24) &&& 255))))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr25,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      typeFlagsEvents,m16,m25,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok16,image16,ok25]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      typeFlagsEvents,m16,m25,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok16,image16,ok25] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      typeFlagsEvents,m16,m25,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok16,image16,ok25]


theorem streamID (e : Boundary rights c s)
    (h : At c s t (c.base+124))
    (in0 : t.regs.rdi = c.a.state)
    (in4 : t.regs.r8 = c.a.connection)
    (in7 : t.regs.r11 = c.a.q.first) :
    ∃ u, Segment rights c.base t (streamIDEvents c) u ∧ At c s u (c.base+199) ∧
      (view u.mem) = ((view t.mem).write64 (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = c.a.connection := by
  have image := loaded e h.frame
  have ok43 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m43 := poke t.mem (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))
  have fr43 : Same c s m43 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m43] at image in0 in4 in7 ok43
  let path : List (Fin 262) := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]
  have run : Located c.base t path ∧ trace t path = (streamIDEvents c) ∧ (∀ o ∈ (streamIDEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamIDEvents,m43,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok43]
  let u := roll t path
  have raw : u.mem = m43 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamIDEvents,m43,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok43]
  have mem : (view u.mem) = ((view t.mem).write64 (c.frame+72) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56)))) := by
    rw [raw]
    simp only [m43,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) (((((((((c.a.q.first >>> 32) &&& 255) <<< 8) ||| ((c.a.q.first >>> 40) &&& 255)) <<< 8) ||| ((c.a.q.first >>> 48) &&& 255)) <<< 8) ||| (c.a.q.first >>> 56))))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr43,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamIDEvents,m43,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok43]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamIDEvents,m43,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok43] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      streamIDEvents,m43,
      h.ipAt,h.stack,h.live,image,in0,in4,in7,ok43]


end Libp2p.YamuxFrame.X86_64
