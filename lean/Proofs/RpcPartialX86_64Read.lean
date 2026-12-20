import Models.RpcPartialX86_64Events
import Proofs.RpcPartialX86_64Scratch

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem emptyFields (e : Boundary rights c s)
    (h : At c s t (c.base+125)) :
    ∃ u, Segment rights c.base t (emptyFieldsEvents c) u ∧ At c s u (c.base+183) ∧
      (view u.mem) = ((((((((((view t.mem).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
  have image := loaded e h.frame
  have ok28 := (e.writes (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  let m28 := poke t.mem (c.frame+72) ((0#64))
  have fr28 : Same c s m28 := Same.writeAt e h.frame (.inl ⟨72,by decide,by decide,by decide,rfl⟩) _
  have image28 := loaded e fr28
  have ok29 := (e.writes (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  let m29 := poke m28 (c.frame+80) ((0#64))
  have fr29 : Same c s m29 := Same.writeAt e fr28 (.inl ⟨80,by decide,by decide,by decide,rfl⟩) _
  have image29 := loaded e fr29
  have ok30 := (e.writes (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  let m30 := poke m29 (c.frame+88) ((0#64))
  have fr30 : Same c s m30 := Same.writeAt e fr29 (.inl ⟨88,by decide,by decide,by decide,rfl⟩) _
  have image30 := loaded e fr30
  have ok31 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m31 := poke m30 (c.frame+96) ((0#64))
  have fr31 : Same c s m31 := Same.writeAt e fr30 (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image31 := loaded e fr31
  have ok32 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m32 := poke m31 (c.frame+104) ((0#64))
  have fr32 : Same c s m32 := Same.writeAt e fr31 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  have image32 := loaded e fr32
  have ok33 := (e.writes (c.frame+112) (.inl ⟨112,by decide,by decide,by decide,rfl⟩))
  let m33 := poke m32 (c.frame+112) ((0#64))
  have fr33 : Same c s m33 := Same.writeAt e fr32 (.inl ⟨112,by decide,by decide,by decide,rfl⟩) _
  have image33 := loaded e fr33
  have ok34 := (e.writes (c.frame+120) (.inl ⟨120,by decide,by decide,by decide,rfl⟩))
  let m34 := poke m33 (c.frame+120) ((0#64))
  have fr34 : Same c s m34 := Same.writeAt e fr33 (.inl ⟨120,by decide,by decide,by decide,rfl⟩) _
  have image34 := loaded e fr34
  have ok35 := (e.writes (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  let m35 := poke m34 (c.frame+128) ((0#64))
  have fr35 : Same c s m35 := Same.writeAt e fr34 (.inl ⟨128,by decide,by decide,by decide,rfl⟩) _
  have image35 := loaded e fr35
  have ok36 := (e.writes (c.frame+136) (.inl ⟨136,by decide,by decide,by decide,rfl⟩))
  let m36 := poke m35 (c.frame+136) ((0#64))
  have fr36 : Same c s m36 := Same.writeAt e fr35 (.inl ⟨136,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m28,m29,m30,m31,m32,m33,m34,m35,m36] at image ok28 image28 ok29 image29 ok30 image30 ok31 image31 ok32 image32 ok33 image33 ok34 image34 ok35 image35 ok36
  let path : List (Fin 205) := [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
  have run : Located c.base t path ∧ trace t path = (emptyFieldsEvents c) ∧ (∀ o ∈ (emptyFieldsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m28,m29,m30,m31,m32,m33,m34,m35,m36,
      h.ipAt,h.stack,h.live,image,ok28,image28,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36]
  let u := roll t path
  have raw : u.mem = m36 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m28,m29,m30,m31,m32,m33,m34,m35,m36,
      h.ipAt,h.stack,h.live,image,ok28,image28,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36]
  have mem : (view u.mem) = ((((((((((view t.mem).write64 (c.frame+72) ((0#64))).write64 (c.frame+80) ((0#64))).write64 (c.frame+88) ((0#64))).write64 (c.frame+96) ((0#64))).write64 (c.frame+104) ((0#64))).write64 (c.frame+112) ((0#64))).write64 (c.frame+120) ((0#64))).write64 (c.frame+128) ((0#64))).write64 (c.frame+136) ((0#64))) := by
    rw [raw]
    simp only [m28,m29,m30,m31,m32,m33,m34,m35,m36,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 72 (by decide) (by decide) (by decide) ((0#64))) 80 (by decide) (by decide) (by decide) ((0#64))) 88 (by decide) (by decide) (by decide) ((0#64))) 96 (by decide) (by decide) (by decide) ((0#64))) 104 (by decide) (by decide) (by decide) ((0#64))) 112 (by decide) (by decide) (by decide) ((0#64))) 120 (by decide) (by decide) (by decide) ((0#64))) 128 (by decide) (by decide) (by decide) ((0#64))) 136 (by decide) (by decide) (by decide) ((0#64)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr36,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m28,m29,m30,m31,m32,m33,m34,m35,m36,
      h.ipAt,h.stack,h.live,image,ok28,image28,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m28,m29,m30,m31,m32,m33,m34,m35,m36,
      h.ipAt,h.stack,h.live,image,ok28,image28,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyFieldsEvents,m28,m29,m30,m31,m32,m33,m34,m35,m36,
      h.ipAt,h.stack,h.live,image,ok28,image28,ok29,image29,ok30,image30,ok31,image31,ok32,image32,ok33,image33,ok34,image34,ok35,image35,ok36]


theorem fieldArgs (e : Boundary rights c s)
    (h : At c s t (c.base+183))
    (val36 : (view t.mem).read64 (c.frame+56) = x)
    (val41 : (view t.mem).read64 (c.frame+64) = y) :
    ∃ u, Segment rights c.base t (fieldArgsEvents c) u ∧ At c s u (c.base+233) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) ∧
      u.regs.rdi = ((c.a.state + x) &&& (-8)) ∧
      u.regs.rsi = c.frame+144 := by
  have image := loaded e h.frame
  have ok37 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get37 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok38 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get38 : peek t.mem (c.frame+56) = x := by
    rw [readView]
    exact val36
  have ok42 := (e.writes (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  let m42 := poke t.mem (c.frame+144) ((x &&& 7))
  have fr42 : Same c s m42 := Same.writeAt e h.frame (.inl ⟨144,by decide,by decide,by decide,rfl⟩) _
  have image42 := loaded e fr42
  have ok43 := (e.reads (c.frame+64) (.inl ⟨64,by decide,by decide,by decide,rfl⟩))
  have get43 : peek m42 (c.frame+64) = y := by
    rw [readView]
    simp only [m42,writeView]
    rw [savedWord e _ (c.frame+144) (c.frame+64) _ ⟨144,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact val41
  have ok44 := (e.writes (c.frame+152) (.inl ⟨152,by decide,by decide,by decide,rfl⟩))
  let m44 := poke m42 (c.frame+152) (y)
  have fr44 : Same c s m44 := Same.writeAt e fr42 (.inl ⟨152,by decide,by decide,by decide,rfl⟩) _
  have image44 := loaded e fr44
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m42,m44] at image ok37 get37 ok38 get38 ok42 image42 ok43 get43 ok44 image44
  let path : List (Fin 205) := [37, 38, 39, 40, 41, 42, 43, 44, 45]
  have run : Located c.base t path ∧ trace t path = (fieldArgsEvents c) ∧ (∀ o ∈ (fieldArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m42,m44,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok42,image42,ok43,get43,ok44,image44]
  let u := roll t path
  have raw : u.mem = m44 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m42,m44,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok42,image42,ok43,get43,ok44,image44]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+144) ((x &&& 7))).write64 (c.frame+152) (y)) := by
    rw [raw]
    simp only [m42,m44,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 144 (by decide) (by decide) (by decide) ((x &&& 7))) 152 (by decide) (by decide) (by decide) (y))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr44,?_,saved⟩,?_,?_⟩,mem,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m42,m44,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok42,image42,ok43,get43,ok44,image44]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m42,m44,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok42,image42,ok43,get43,ok44,image44] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldArgsEvents,m42,m44,
      h.ipAt,h.stack,h.live,image,ok37,get37,ok38,get38,ok42,image42,ok43,get43,ok44,image44]


theorem fieldStatus (e : Boundary rights c s)
    (h : At c s t (c.base+238))
    (val45 : (view t.mem).read64 (c.frame+144) = x) :
    ∃ u, Segment rights c.base t (fieldStatusEvents c) u ∧ At c s u (c.base+246) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok47 := (e.reads (c.frame+144) (.inl ⟨144,by decide,by decide,by decide,rfl⟩))
  have get47 : peek t.mem (c.frame+144) = x := by
    rw [readView]
    exact val45
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok47 get47
  let path : List (Fin 205) := [47]
  have run : Located c.base t path ∧ trace t path = (fieldStatusEvents c) ∧ (∀ o ∈ (fieldStatusEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok47,get47]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok47,get47]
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
      h.ipAt,h.stack,h.live,image,ok47,get47]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok47,get47] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fieldStatusEvents,
      h.ipAt,h.stack,h.live,image,ok47,get47]


end Libp2p.RpcPartial.X86_64
