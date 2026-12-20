import Models.RpcMsgX86_64ExtraEvents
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


theorem allocArgs (e : Boundary rights c s)
    (h : At c s t (c.base+806))
    (in1 : t.regs.rsi = c.a.actions)
    (in5 : t.regs.r9 = x)
    (in6 : t.regs.r10 = y)
    (in7 : t.regs.r11 = v) :
    ∃ u, Segment rights c.base t (allocArgsEvents c) u ∧ At c s u (c.base+854) ∧
      (view u.mem) = ((((view t.mem).write64 (c.frame+480) ((x + c.a.actions))).write64 (c.frame+488) (v)).write64 (c.frame+496) ((y + v))) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+80 ∧
      u.regs.rdx = c.frame+472 := by
  have image := loaded e h.frame
  have ok163 := (e.writes (c.frame+480) (.inl ⟨480,by decide,by decide,by decide,rfl⟩))
  let m163 := poke t.mem (c.frame+480) ((x + c.a.actions))
  have fr163 : Same c s m163 := Same.writeAt e h.frame (.inl ⟨480,by decide,by decide,by decide,rfl⟩) _
  have image163 := loaded e fr163
  have ok164 := (e.writes (c.frame+488) (.inl ⟨488,by decide,by decide,by decide,rfl⟩))
  let m164 := poke m163 (c.frame+488) (v)
  have fr164 : Same c s m164 := Same.writeAt e fr163 (.inl ⟨488,by decide,by decide,by decide,rfl⟩) _
  have image164 := loaded e fr164
  have ok166 := (e.writes (c.frame+496) (.inl ⟨496,by decide,by decide,by decide,rfl⟩))
  let m166 := poke m164 (c.frame+496) ((y + v))
  have fr166 : Same c s m166 := Same.writeAt e fr164 (.inl ⟨496,by decide,by decide,by decide,rfl⟩) _
  have image166 := loaded e fr166
  have ok167 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get167 : peek m166 (c.frame+16) = c.a.state := by
    rw [readView]
    simp only [m163,m164,m166,writeView]
    rw [savedWord e _ (c.frame+496) (c.frame+16) _ ⟨496,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+488) (c.frame+16) _ ⟨488,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+480) (c.frame+16) _ ⟨480,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])]
    exact h.saved.state
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m163,m164,m166] at image in1 in5 in6 in7 ok163 image163 ok164 image164 ok166 image166 ok167 get167
  let path : List (Fin 250) := [162, 163, 164, 165, 166, 167, 168, 169]
  have run : Located c.base t path ∧ trace t path = (allocArgsEvents c) ∧ (∀ o ∈ (allocArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocArgsEvents,m163,m164,m166,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,in7,ok163,image163,ok164,image164,ok166,image166,ok167,get167]
  let u := roll t path
  have raw : u.mem = m166 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocArgsEvents,m163,m164,m166,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,in7,ok163,image163,ok164,image164,ok166,image166,ok167,get167]
  have mem : (view u.mem) = ((((view t.mem).write64 (c.frame+480) ((x + c.a.actions))).write64 (c.frame+488) (v)).write64 (c.frame+496) ((y + v))) := by
    rw [raw]
    simp only [m163,m164,m166,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e (Slots.scratch e h.saved 480 (by decide) (by decide) (by decide) ((x + c.a.actions))) 488 (by decide) (by decide) (by decide) (v)) 496 (by decide) (by decide) (by decide) ((y + v)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr166,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocArgsEvents,m163,m164,m166,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,in7,ok163,image163,ok164,image164,ok166,image166,ok167,get167]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocArgsEvents,m163,m164,m166,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,in7,ok163,image163,ok164,image164,ok166,image166,ok167,get167] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      allocArgsEvents,m163,m164,m166,
      h.ipAt,h.stack,h.live,image,in1,in5,in6,in7,ok163,image163,ok164,image164,ok166,image166,ok167,get167]


theorem readOff (e : Boundary rights c s)
    (h : At c s t (c.base+859))
    (val163 : (view t.mem).read64 (c.frame+472) = x) :
    ∃ u, Segment rights c.base t (readOffEvents c) u ∧ At c s u (c.base+867) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r9 = x := by
  have image := loaded e h.frame
  have ok171 := (e.reads (c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩))
  have get171 : peek t.mem (c.frame+472) = x := by
    rw [readView]
    exact val163
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok171 get171
  let path : List (Fin 250) := [171]
  have run : Located c.base t path ∧ trace t path = (readOffEvents c) ∧ (∀ o ∈ (readOffEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOffEvents,
      h.ipAt,h.stack,h.live,image,ok171,get171]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOffEvents,
      h.ipAt,h.stack,h.live,image,ok171,get171]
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
      readOffEvents,
      h.ipAt,h.stack,h.live,image,ok171,get171]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOffEvents,
      h.ipAt,h.stack,h.live,image,ok171,get171] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readOffEvents,
      h.ipAt,h.stack,h.live,image,ok171,get171]


theorem dataDest (e : Boundary rights c s)
    (h : At c s t (c.base+877))
    (in5 : t.regs.r9 = x)
    (val167 : (view t.mem).read64 (c.frame+80) = y) :
    ∃ u, Segment rights c.base t (dataDestEvents c) u ∧ At c s u (c.base+890) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = c.a.state ∧
      u.regs.r9 = (x + c.a.state) ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok174 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get174 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok176 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get176 : peek t.mem (c.frame+80) = y := by
    rw [readView]
    exact val167
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok174 get174 ok176 get176
  let path : List (Fin 250) := [174, 175, 176]
  have run : Located c.base t path ∧ trace t path = (dataDestEvents c) ∧ (∀ o ∈ (dataDestEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataDestEvents,
      h.ipAt,h.stack,h.live,image,in5,ok174,get174,ok176,get176]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataDestEvents,
      h.ipAt,h.stack,h.live,image,in5,ok174,get174,ok176,get176]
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
      dataDestEvents,
      h.ipAt,h.stack,h.live,image,in5,ok174,get174,ok176,get176]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataDestEvents,
      h.ipAt,h.stack,h.live,image,in5,ok174,get174,ok176,get176] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataDestEvents,
      h.ipAt,h.stack,h.live,image,in5,ok174,get174,ok176,get176]


theorem dataStart (e : Boundary rights c s)
    (h : At c s t (c.base+896))
    (in4 : t.regs.r8 = c.a.state)
    (in5 : t.regs.r9 = x)
    (in6 : t.regs.r10 = y)
    (val169 : (view t.mem).read64 (c.frame+72) = v) :
    ∃ u, Segment rights c.base t (dataStartEvents c) u ∧ At c s u (c.base+904) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (c.a.state + v) ∧
      u.regs.r9 = x ∧
      u.regs.r10 = y := by
  have image := loaded e h.frame
  have ok179 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get179 : peek t.mem (c.frame+72) = v := by
    rw [readView]
    exact val169
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 in6 ok179 get179
  let path : List (Fin 250) := [179, 180]
  have run : Located c.base t path ∧ trace t path = (dataStartEvents c) ∧ (∀ o ∈ (dataStartEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataStartEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok179,get179]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataStartEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok179,get179]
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
      dataStartEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok179,get179]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataStartEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok179,get179] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      dataStartEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok179,get179]


end Libp2p.RpcMsg.X86_64
