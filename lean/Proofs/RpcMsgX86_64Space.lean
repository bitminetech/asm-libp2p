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


theorem saveSlot (e : Boundary rights c s)
    (h : At c s t (c.base+730))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (in7 : t.regs.r11 = v) :
    ∃ u, Segment rights c.base t (saveSlotEvents c) u ∧ At c s u (c.base+751) ∧
      (view u.mem) = (((view t.mem).write64 (c.frame+96) (y)).write64 (c.frame+104) ((((v + 1) <<< 32) ||| x))) := by
  have image := loaded e h.frame
  have ok144 := (e.writes (c.frame+96) (.inl ⟨96,by decide,by decide,by decide,rfl⟩))
  let m144 := poke t.mem (c.frame+96) (y)
  have fr144 : Same c s m144 := Same.writeAt e h.frame (.inl ⟨96,by decide,by decide,by decide,rfl⟩) _
  have image144 := loaded e fr144
  have ok148 := (e.writes (c.frame+104) (.inl ⟨104,by decide,by decide,by decide,rfl⟩))
  let m148 := poke m144 (c.frame+104) ((((v + 1) <<< 32) ||| x))
  have fr148 : Same c s m148 := Same.writeAt e fr144 (.inl ⟨104,by decide,by decide,by decide,rfl⟩) _
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m144,m148] at image in4 in5 in7 ok144 image144 ok148
  let path : List (Fin 250) := [144, 145, 146, 147, 148]
  have run : Located c.base t path ∧ trace t path = (saveSlotEvents c) ∧ (∀ o ∈ (saveSlotEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveSlotEvents,m144,m148,
      h.ipAt,h.stack,h.live,image,in4,in5,in7,ok144,image144,ok148]
  let u := roll t path
  have raw : u.mem = m148 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveSlotEvents,m144,m148,
      h.ipAt,h.stack,h.live,image,in4,in5,in7,ok144,image144,ok148]
  have mem : (view u.mem) = (((view t.mem).write64 (c.frame+96) (y)).write64 (c.frame+104) ((((v + 1) <<< 32) ||| x))) := by
    rw [raw]
    simp only [m144,m148,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact (Slots.scratch e (Slots.scratch e h.saved 96 (by decide) (by decide) (by decide) (y)) 104 (by decide) (by decide) (by decide) ((((v + 1) <<< 32) ||| x)))
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr148,?_,saved⟩,?_,?_⟩,mem⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveSlotEvents,m144,m148,
      h.ipAt,h.stack,h.live,image,in4,in5,in7,ok144,image144,ok148]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveSlotEvents,m144,m148,
      h.ipAt,h.stack,h.live,image,in4,in5,in7,ok144,image144,ok148] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      saveSlotEvents,m144,m148,
      h.ipAt,h.stack,h.live,image,in4,in5,in7,ok144,image144,ok148]


theorem readSpace (e : Boundary rights c s)
    (h : At c s t (c.base+751))
    (fit150 : c.a.readWord (c.a.actions))
    (val142 : (view t.mem).read64 (c.a.actions) = word c.a.q.capacity)
    (fit151 : c.a.readWord (c.a.actions+8))
    (val143 : (view t.mem).read64 (c.a.actions+8) = word c.a.q.first)
    (fit152 : c.a.readWord (c.a.actions+16))
    (val144 : (view t.mem).read64 (c.a.actions+16) = word c.a.q.count) :
    ∃ u, Segment rights c.base t (readSpaceEvents c) u ∧ At c s u (c.base+773) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = c.a.actions ∧
      u.regs.r8 = (word c.a.q.capacity - (word c.a.q.first + word c.a.q.count)) ∧
      u.regs.r9 = (word c.a.q.first + word c.a.q.count) ∧
      u.regs.r10 = word c.a.q.count := by
  have image := loaded e h.frame
  have ok149 := (e.reads (c.frame+32) (.inl ⟨32,by decide,by decide,by decide,rfl⟩))
  have get149 : peek t.mem (c.frame+32) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  have ok150 := (e.reads (c.a.actions) (.inr (.inl fit150)))
  have get150 : peek t.mem (c.a.actions) = word c.a.q.capacity := by
    rw [readView]
    exact val142
  have ok151 := (e.reads (c.a.actions+8) (.inr (.inl fit151)))
  have get151 : peek t.mem (c.a.actions+8) = word c.a.q.first := by
    rw [readView]
    exact val143
  have ok152 := (e.reads (c.a.actions+16) (.inr (.inl fit152)))
  have get152 : peek t.mem (c.a.actions+16) = word c.a.q.count := by
    rw [readView]
    exact val144
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok149 get149 ok150 get150 ok151 get151 ok152 get152
  let path : List (Fin 250) := [149, 150, 151, 152, 153, 154]
  have run : Located c.base t path ∧ trace t path = (readSpaceEvents c) ∧ (∀ o ∈ (readSpaceEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readSpaceEvents,
      h.ipAt,h.stack,h.live,image,ok149,get149,ok150,get150,ok151,get151,ok152,get152]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readSpaceEvents,
      h.ipAt,h.stack,h.live,image,ok149,get149,ok150,get150,ok151,get151,ok152,get152]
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
      readSpaceEvents,
      h.ipAt,h.stack,h.live,image,ok149,get149,ok150,get150,ok151,get151,ok152,get152]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readSpaceEvents,
      h.ipAt,h.stack,h.live,image,ok149,get149,ok150,get150,ok151,get151,ok152,get152] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readSpaceEvents,
      h.ipAt,h.stack,h.live,image,ok149,get149,ok150,get150,ok151,get151,ok152,get152]


theorem required (e : Boundary rights c s) (len : Word)
    (h : At c s t (c.base+773))
    (in1 : t.regs.rsi = c.a.actions)
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (in6 : t.regs.r10 = v)
    (val147 : (view t.mem).read64 (c.frame+128) = len) :
    ∃ u, Segment rights c.base t (requiredEvents c) u ∧ At c s u (c.base+796) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rsi = c.a.actions ∧
      u.regs.r8 = x ∧
      u.regs.r9 = y ∧
      u.regs.r10 = v ∧
      u.regs.r11 = ((len + 63) &&& (-8)) ∧
      u.regs.rax = (1#64) := by
  have image := loaded e h.frame
  have ok155 := (e.reads (c.frame+128) (.inl ⟨128,by decide,by decide,by decide,rfl⟩))
  have get155 : peek t.mem (c.frame+128) = len := by
    rw [readView]
    exact val147
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in1 in4 in5 in6 ok155 get155
  let path : List (Fin 250) := [155, 156, 157, 158]
  have run : Located c.base t path ∧ trace t path = (requiredEvents c) ∧ (∀ o ∈ (requiredEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      requiredEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,in6,ok155,get155]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      requiredEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,in6,ok155,get155]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      requiredEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,in6,ok155,get155]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      requiredEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,in6,ok155,get155] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      requiredEvents,
      h.ipAt,h.stack,h.live,image,in1,in4,in5,in6,ok155,get155]


end Libp2p.RpcMsg.X86_64
