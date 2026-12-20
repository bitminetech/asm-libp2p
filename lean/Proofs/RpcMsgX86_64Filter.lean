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


theorem locateRow (e : Boundary rights c s)
    (h : At c s t (c.base+538))
    (in4 : t.regs.r8 = x)
    (fit103 : c.a.readWord (c.a.state+1344))
    (val96 : (view t.mem).read64 (c.a.state+1344) = word c.a.q.table) :
    ∃ u, Segment rights c.base t (locateRowEvents c) u ∧ At c s u (c.base+567) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r10 = ((word c.a.q.table + c.a.state) + (x * (456#64))) := by
  have image := loaded e h.frame
  have ok102 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get102 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok103 := (e.reads (c.a.state+1344) (.inr (.inl fit103)))
  have get103 : peek t.mem (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    exact val96
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 ok102 get102 ok103 get103
  let path : List (Fin 250) := [102, 103, 104, 105, 106, 107]
  have run : Located c.base t path ∧ trace t path = (locateRowEvents c) ∧ (∀ o ∈ (locateRowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locateRowEvents,
      h.ipAt,h.stack,h.live,image,in4,ok102,get102,ok103,get103]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locateRowEvents,
      h.ipAt,h.stack,h.live,image,in4,ok102,get102,ok103,get103]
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
      locateRowEvents,
      h.ipAt,h.stack,h.live,image,in4,ok102,get102,ok103,get103]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locateRowEvents,
      h.ipAt,h.stack,h.live,image,in4,ok102,get102,ok103,get103] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      locateRowEvents,
      h.ipAt,h.stack,h.live,image,in4,ok102,get102,ok103,get103]


theorem inspectRow (e : Boundary rights c s)
    (h : At c s t (c.base+567))
    (in0 : t.regs.rdi = c.a.state)
    (in6 : t.regs.r10 = x)
    (fit108 : c.a.readWord (x+8))
    (val101 : (view t.mem).read64 (x+8) = y) :
    ∃ u, Segment rights c.base t (inspectRowEvents c x) u ∧ At c s u (c.base+575) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r11 = (y &&& 1) := by
  have image := loaded e h.frame
  have ok108 := (e.reads (x+8) (.inr (.inl fit108)))
  have get108 : peek t.mem (x+8) = y := by
    rw [readView]
    exact val101
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in6 ok108 get108
  let path : List (Fin 250) := [108, 109]
  have run : Located c.base t path ∧ trace t path = (inspectRowEvents c x) ∧ (∀ o ∈ (inspectRowEvents c x), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inspectRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok108,get108]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inspectRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok108,get108]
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
      inspectRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok108,get108]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inspectRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok108,get108] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inspectRowEvents,
      h.ipAt,h.stack,h.live,image,in0,in6,ok108,get108]


theorem readFlag (e : Boundary rights c s)
    (h : At c s t (c.base+585))
    (in0 : t.regs.rdi = c.a.state)
    (val104 : (view t.mem).read64 (c.frame+88) = x) :
    ∃ u, Segment rights c.base t (readFlagEvents c) u ∧ At c s u (c.base+590) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = x := by
  have image := loaded e h.frame
  have ok112 := (e.reads (c.frame+88) (.inl ⟨88,by decide,by decide,by decide,rfl⟩))
  have get112 : peek t.mem (c.frame+88) = x := by
    rw [readView]
    exact val104
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok112 get112
  let path : List (Fin 250) := [112]
  have run : Located c.base t path ∧ trace t path = (readFlagEvents c) ∧ (∀ o ∈ (readFlagEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,ok112,get112]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,ok112,get112]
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
      readFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,ok112,get112]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,ok112,get112] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readFlagEvents,
      h.ipAt,h.stack,h.live,image,in0,ok112,get112]


theorem readLimit (e : Boundary rights c s)
    (h : At c s t (c.base+596))
    (in0 : t.regs.rdi = c.a.state)
    (val106 : (view t.mem).read64 (c.frame+80) = x)
    (fit116 : c.a.readWord (c.a.state+696))
    (val107 : (view t.mem).read64 (c.a.state+696) = c.a.q.limit) :
    ∃ u, Segment rights c.base t (readLimitEvents c) u ∧ At c s u (c.base+608) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.r8 = x ∧
      u.regs.r9 = c.a.q.limit := by
  have image := loaded e h.frame
  have ok115 := (e.reads (c.frame+80) (.inl ⟨80,by decide,by decide,by decide,rfl⟩))
  have get115 : peek t.mem (c.frame+80) = x := by
    rw [readView]
    exact val106
  have ok116 := (e.reads (c.a.state+696) (.inr (.inl fit116)))
  have get116 : peek t.mem (c.a.state+696) = c.a.q.limit := by
    rw [readView]
    exact val107
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 ok115 get115 ok116 get116
  let path : List (Fin 250) := [115, 116]
  have run : Located c.base t path ∧ trace t path = (readLimitEvents c) ∧ (∀ o ∈ (readLimitEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readLimitEvents,
      h.ipAt,h.stack,h.live,image,in0,ok115,get115,ok116,get116]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readLimitEvents,
      h.ipAt,h.stack,h.live,image,in0,ok115,get115,ok116,get116]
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
      readLimitEvents,
      h.ipAt,h.stack,h.live,image,in0,ok115,get115,ok116,get116]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readLimitEvents,
      h.ipAt,h.stack,h.live,image,in0,ok115,get115,ok116,get116] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readLimitEvents,
      h.ipAt,h.stack,h.live,image,in0,ok115,get115,ok116,get116]


end Libp2p.RpcMsg.X86_64
