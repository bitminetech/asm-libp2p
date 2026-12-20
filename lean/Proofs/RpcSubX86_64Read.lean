import Models.RpcSubX86_64Events
import Proofs.RpcSubX86_64Scratch

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem fieldArgs (e : Boundary rights c s)
    (h : At c s t (c.base+120))
    (val26 : (view t.mem).read64 (c.frame+56) = x)
    (val31 : (view t.mem).read64 (c.frame+64) = y) :
    ∃ u, Segment rights c.base t (fieldArgsEvents c) u ∧ At c s u (c.base+170) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.rdi = ((c.a.state + x) &&& (-8)) ∧
      u.regs.rsi = c.frame+144 := by
  have image := loaded e h.frame
  have ok25 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get25 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok26 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get26 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val26
  have ok30 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m30 := poke t.mem (c.frame+144) ((x &&& 7))
  have fr30 : Same c s m30 := Same.writeAt e h.frame (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image30 := loaded e fr30
  have ok31 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get31 : peek m30 (c.frame+64) = y := by
    rw [readView]
    simp only [m30,writeView]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val31
  have ok32 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m32 := poke m30 (c.frame+152) (y)
  have fr32 : Same c s m32 := Same.writeAt e fr30 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image32 := loaded e fr32
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m30,m32] at image ok25 get25 ok26 get26 ok30 image30 ok31 get31 ok32 image32
  let path : List (Fin 239) := [25, 26, 27, 28, 29, 30, 31, 32, 33]
  have run : Located c.base t path ∧ trace t path = (fieldArgsEvents c) ∧ (∀ o ∈ (fieldArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m30,m32,
      h.ipAt,h.stack,h.live,image,ok25,get25,ok26,get26,ok30,image30,ok31,get31,ok32,image32]
  let u := roll t path
  have raw : u.mem = m32 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m30,m32,
      h.ipAt,h.stack,h.live,image,ok25,get25,ok26,get26,ok30,image30,ok31,get31,ok32,image32]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    rw [raw]
    simp only [m30,m32,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr32,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m30,m32,
      h.ipAt,h.stack,h.live,image,ok25,get25,ok26,get26,ok30,image30,ok31,get31,ok32,image32]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m30,m32,
      h.ipAt,h.stack,h.live,image,ok25,get25,ok26,get26,ok30,image30,ok31,get31,ok32,image32] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m30,m32,
      h.ipAt,h.stack,h.live,image,ok25,get25,ok26,get26,ok30,image30,ok31,get31,ok32,image32]


theorem fieldStatus (e : Boundary rights c s)
    (h : At c s t (c.base+175))
    (val35 : (view t.mem).read64 (c.frame+144) = x) :
    ∃ u, Segment rights c.base t (fieldStatusEvents c) u ∧ At c s u (c.base+183) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok35 := (e.reads (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  have get35 : peek t.mem (c.frame+144) = x := by
    rw [readView]
    exact val35
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok35 get35
  let path : List (Fin 239) := [35]
  have run : Located c.base t path ∧ trace t path = (fieldStatusEvents c) ∧ (∀ o ∈ (fieldStatusEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok35,get35]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok35,get35]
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
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok35,get35]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok35,get35] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok35,get35]


theorem advanceField (e : Boundary rights c s)
    (h : At c s t (c.base+203))
    (val38 : (view t.mem).read64 (c.frame+56) = x)
    (val39 : (view t.mem).read64 (c.frame+64) = y)
    (val40 : (view t.mem).read64 (c.frame+184) = v) :
    ∃ u, Segment rights c.base t (advanceFieldEvents c) u ∧ At c s u (c.base+237) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok40 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get40 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val38
  have ok41 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get41 : peek t.mem (c.frame+64) = y := by
    rw [readView]
    exact val39
  have ok42 := (e.reads (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  have get42 : peek t.mem (c.frame+184) = v := by
    rw [readView]
    exact val40
  have ok44 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m44 := poke t.mem (c.frame+64) ((y - v))
  have fr44 : Same c s m44 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image44 := loaded e fr44
  have ok46 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m46 := poke m44 (c.frame+56) ((v + x))
  have fr46 : Same c s m46 := Same.writeAt e fr44 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m44,m46] at image ok40 get40 ok41 get41 ok42 get42 ok44 image44 ok46
  let path : List (Fin 239) := [40, 41, 42, 43, 44, 45, 46]
  have run : Located c.base t path ∧ trace t path = (advanceFieldEvents c) ∧ (∀ o ∈ (advanceFieldEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m44,m46,
      h.ipAt,h.stack,h.live,image,ok40,get40,ok41,get41,ok42,get42,ok44,image44,ok46]
  let u := roll t path
  have raw : u.mem = m46 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m44,m46,
      h.ipAt,h.stack,h.live,image,ok40,get40,ok41,get41,ok42,get42,ok44,image44,ok46]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    rw [raw]
    simp only [m44,m46,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr46,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m44,m46,
      h.ipAt,h.stack,h.live,image,ok40,get40,ok41,get41,ok42,get42,ok44,image44,ok46]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m44,m46,
      h.ipAt,h.stack,h.live,image,ok40,get40,ok41,get41,ok42,get42,ok44,image44,ok46] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m44,m46,
      h.ipAt,h.stack,h.live,image,ok40,get40,ok41,get41,ok42,get42,ok44,image44,ok46]


theorem fieldData (e : Boundary rights c s) (key wire value : Word)
    (h : At c s t (c.base+237))
    (in4 : t.regs.r8 = x)
    (val45 : (view t.mem).read64 (c.frame+152) = key)
    (val46 : (view t.mem).read64 (c.frame+160) = wire)
    (val47 : (view t.mem).read64 (c.frame+168) = value) :
    ∃ u, Segment rights c.base t (fieldDataEvents c) u ∧ At c s u (c.base+261) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = key ∧
      u.regs.r10 = wire ∧
      u.regs.r11 = value := by
  have image := loaded e h.frame
  have ok47 := (e.reads (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  have get47 : peek t.mem (c.frame+152) = key := by
    rw [readView]
    exact val45
  have ok48 := (e.reads (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  have get48 : peek t.mem (c.frame+160) = wire := by
    rw [readView]
    exact val46
  have ok49 := (e.reads (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  have get49 : peek t.mem (c.frame+168) = value := by
    rw [readView]
    exact val47
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok47 get47 ok48 get48 ok49 get49
  let path : List (Fin 239) := [47, 48, 49]
  have run : Located c.base t path ∧ trace t path = (fieldDataEvents c) ∧ (∀ o ∈ (fieldDataEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok47,get47,ok48,get48,ok49,get49]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok47,get47,ok48,get48,ok49,get49]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok47,get47,ok48,get48,ok49,get49]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok47,get47,ok48,get48,ok49,get49] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok47,get47,ok48,get48,ok49,get49]


end Libp2p.RpcSub.X86_64
