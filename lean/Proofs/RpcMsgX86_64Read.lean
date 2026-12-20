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


theorem fieldArgs (e : Boundary rights c s)
    (h : At c s t (c.base+125))
    (val27 : (view t.mem).read64 (c.frame+56) = x)
    (val32 : (view t.mem).read64 (c.frame+64) = y) :
    ∃ u, Segment rights c.base t (fieldArgsEvents c) u ∧ At c s u (c.base+175) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.rdi = ((c.a.state + x) &&& (-8)) ∧
      u.regs.rsi = c.frame+144 := by
  have image := loaded e h.frame
  have ok26 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get26 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok27 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get27 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val27
  have ok31 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m31 := poke t.mem (c.frame+144) ((x &&& 7))
  have fr31 : Same c s m31 := Same.writeAt e h.frame (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image31 := loaded e fr31
  have ok32 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get32 : peek m31 (c.frame+64) = y := by
    rw [readView]
    simp only [m31,writeView]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val32
  have ok33 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m33 := poke m31 (c.frame+152) (y)
  have fr33 : Same c s m33 := Same.writeAt e fr31 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image33 := loaded e fr33
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m31,m33] at image ok26 get26 ok27 get27 ok31 image31 ok32 get32 ok33 image33
  let path : List (Fin 250) := [26, 27, 28, 29, 30, 31, 32, 33, 34]
  have run : Located c.base t path ∧ trace t path = (fieldArgsEvents c) ∧ (∀ o ∈ (fieldArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,ok26,get26,ok27,get27,ok31,image31,ok32,get32,ok33,image33]
  let u := roll t path
  have raw : u.mem = m33 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,ok26,get26,ok27,get27,ok31,image31,ok32,get32,ok33,image33]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    rw [raw]
    simp only [m31,m33,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr33,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,ok26,get26,ok27,get27,ok31,image31,ok32,get32,ok33,image33]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,ok26,get26,ok27,get27,ok31,image31,ok32,get32,ok33,image33] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m31,m33,
      h.ipAt,h.stack,h.live,image,ok26,get26,ok27,get27,ok31,image31,ok32,get32,ok33,image33]


theorem fieldStatus (e : Boundary rights c s)
    (h : At c s t (c.base+180))
    (val36 : (view t.mem).read64 (c.frame+144) = x) :
    ∃ u, Segment rights c.base t (fieldStatusEvents c) u ∧ At c s u (c.base+188) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok36 := (e.reads (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  have get36 : peek t.mem (c.frame+144) = x := by
    rw [readView]
    exact val36
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok36 get36
  let path : List (Fin 250) := [36]
  have run : Located c.base t path ∧ trace t path = (fieldStatusEvents c) ∧ (∀ o ∈ (fieldStatusEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok36,get36]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok36,get36]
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
      h.ipAt,h.stack,h.live,image,ok36,get36]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok36,get36] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok36,get36]


theorem advanceField (e : Boundary rights c s)
    (h : At c s t (c.base+208))
    (val39 : (view t.mem).read64 (c.frame+56) = x)
    (val40 : (view t.mem).read64 (c.frame+64) = y)
    (val41 : (view t.mem).read64 (c.frame+184) = v) :
    ∃ u, Segment rights c.base t (advanceFieldEvents c) u ∧ At c s u (c.base+242) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok41 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get41 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val39
  have ok42 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get42 : peek t.mem (c.frame+64) = y := by
    rw [readView]
    exact val40
  have ok43 := (e.reads (c.frame+184) (.inl ⟨184,by decide,by decide,by decide,rfl⟩))
  have get43 : peek t.mem (c.frame+184) = v := by
    rw [readView]
    exact val41
  have ok45 := (e.writes (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  let m45 := poke t.mem (c.frame+64) ((y - v))
  have fr45 : Same c s m45 := Same.writeAt e h.frame (.inl ⟨64,by decide,by decide,by decide,rfl⟩) _
  have image45 := loaded e fr45
  have ok47 := (e.writes (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  let m47 := poke m45 (c.frame+56) ((v + x))
  have fr47 : Same c s m47 := Same.writeAt e fr45 (.inl ⟨56,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m45,m47] at image ok41 get41 ok42 get42 ok43 get43 ok45 image45 ok47
  let path : List (Fin 250) := [41, 42, 43, 44, 45, 46, 47]
  have run : Located c.base t path ∧ trace t path = (advanceFieldEvents c) ∧ (∀ o ∈ (advanceFieldEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m45,m47,
      h.ipAt,h.stack,h.live,image,ok41,get41,ok42,get42,ok43,get43,ok45,image45,ok47]
  let u := roll t path
  have raw : u.mem = m47 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m45,m47,
      h.ipAt,h.stack,h.live,image,ok41,get41,ok42,get42,ok43,get43,ok45,image45,ok47]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+64) ((y - v))).write64 (c.frame+56) ((v + x))) := by
    rw [raw]
    simp only [m45,m47,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 64 (by decide) (by decide) (by decide) ((y - v))) 56 (by decide) (by decide) (by decide) ((v + x)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr47,?_,saved⟩,?_,?_⟩,mem,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m45,m47,
      h.ipAt,h.stack,h.live,image,ok41,get41,ok42,get42,ok43,get43,ok45,image45,ok47]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m45,m47,
      h.ipAt,h.stack,h.live,image,ok41,get41,ok42,get42,ok43,get43,ok45,image45,ok47] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceFieldEvents,m45,m47,
      h.ipAt,h.stack,h.live,image,ok41,get41,ok42,get42,ok43,get43,ok45,image45,ok47]


theorem fieldData (e : Boundary rights c s) (key wire value : Word)
    (h : At c s t (c.base+242))
    (in4 : t.regs.r8 = x)
    (val46 : (view t.mem).read64 (c.frame+152) = key)
    (val47 : (view t.mem).read64 (c.frame+160) = wire)
    (val48 : (view t.mem).read64 (c.frame+168) = value) :
    ∃ u, Segment rights c.base t (fieldDataEvents c) u ∧ At c s u (c.base+266) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = key ∧
      u.regs.r10 = wire ∧
      u.regs.r11 = value := by
  have image := loaded e h.frame
  have ok48 := (e.reads (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  have get48 : peek t.mem (c.frame+152) = key := by
    rw [readView]
    exact val46
  have ok49 := (e.reads (c.frame+160) (.inl ⟨160,by decide,by decide,by decide,rfl⟩))
  have get49 : peek t.mem (c.frame+160) = wire := by
    rw [readView]
    exact val47
  have ok50 := (e.reads (c.frame+168) (.inl ⟨168,by decide,by decide,by decide,rfl⟩))
  have get50 : peek t.mem (c.frame+168) = value := by
    rw [readView]
    exact val48
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok48 get48 ok49 get49 ok50 get50
  let path : List (Fin 250) := [48, 49, 50]
  have run : Located c.base t path ∧ trace t path = (fieldDataEvents c) ∧ (∀ o ∈ (fieldDataEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok48,get48,ok49,get49,ok50,get50]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok48,get48,ok49,get49,ok50,get50]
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
      h.ipAt,h.stack,h.live,image,in4,ok48,get48,ok49,get49,ok50,get50]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok48,get48,ok49,get49,ok50,get50] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldDataEvents,
      h.ipAt,h.stack,h.live,image,in4,ok48,get48,ok49,get49,ok50,get50]


end Libp2p.RpcMsg.X86_64
