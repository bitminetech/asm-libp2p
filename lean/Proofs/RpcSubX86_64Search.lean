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


theorem getSubscription (e : Boundary rights c s)
    (h : At c s t (c.base+561))
    (val101 : (view t.mem).read64 (c.frame+72) = x) :
    ∃ u, Segment rights c.base t (getSubscriptionEvents c) u ∧ At c s u (c.base+566) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r10 = x := by
  have image := loaded e h.frame
  have ok109 := (e.reads (c.frame+72) (.inl ⟨72,by decide,by decide,by decide,rfl⟩))
  have get109 : peek t.mem (c.frame+72) = x := by
    rw [readView]
    exact val101
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok109 get109
  let path : List (Fin 239) := [109]
  have run : Located c.base t path ∧ trace t path = (getSubscriptionEvents c) ∧ (∀ o ∈ (getSubscriptionEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSubscriptionEvents,
      h.ipAt,h.stack,h.live,image,ok109,get109]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSubscriptionEvents,
      h.ipAt,h.stack,h.live,image,ok109,get109]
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
      getSubscriptionEvents,
      h.ipAt,h.stack,h.live,image,ok109,get109]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSubscriptionEvents,
      h.ipAt,h.stack,h.live,image,ok109,get109] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSubscriptionEvents,
      h.ipAt,h.stack,h.live,image,ok109,get109]


theorem freeArgs (e : Boundary rights c s)
    (h : At c s t (c.base+576))
    (fit113 : c.a.readWord (c.a.state+1344))
    (val104 : (view t.mem).read64 (c.a.state+1344) = word c.a.q.table)
    (fit115 : c.a.readWord (c.a.state+1352))
    (val106 : (view t.mem).read64 (c.a.state+1352) = word c.a.q.entries.length) :
    ∃ u, Segment rights c.base t (freeArgsEvents c) u ∧ At c s u (c.base+605) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (0#64) ∧
      u.regs.r9 = (word c.a.q.table + c.a.state) ∧
      u.regs.r10 = word c.a.q.entries.length := by
  have image := loaded e h.frame
  have ok112 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get112 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok113 := (e.reads (c.a.state+1344) (.inr (.inl fit113)))
  have get113 : peek t.mem (c.a.state+1344) = word c.a.q.table := by
    rw [readView]
    exact val104
  have ok115 := (e.reads (c.a.state+1352) (.inr (.inl fit115)))
  have get115 : peek t.mem (c.a.state+1352) = word c.a.q.entries.length := by
    rw [readView]
    exact val106
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok112 get112 ok113 get113 ok115 get115
  let path : List (Fin 239) := [112, 113, 114, 115, 116]
  have run : Located c.base t path ∧ trace t path = (freeArgsEvents c) ∧ (∀ o ∈ (freeArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,ok112,get112,ok113,get113,ok115,get115]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,ok112,get112,ok113,get113,ok115,get115]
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
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,ok112,get112,ok113,get113,ok115,get115]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,ok112,get112,ok113,get113,ok115,get115] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      freeArgsEvents,
      h.ipAt,h.stack,h.live,image,ok112,get112,ok113,get113,ok115,get115]


theorem checkRow (e : Boundary rights c s) (ix : Nat)
    (h : At c s t (c.base+615))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = (c.a.topic ix))
    (in6 : t.regs.r10 = y)
    (fit119 : c.a.readWord ((c.a.topic ix)))
    (val110 : (view t.mem).read64 ((c.a.topic ix)) = v) :
    ∃ u, Segment rights c.base t (checkRowEvents c ix) u ∧ At c s u (c.base+618) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = x ∧
      u.regs.r9 = (c.a.topic ix) ∧
      u.regs.r10 = y ∧
      u.regs.r11 = v := by
  have image := loaded e h.frame
  have ok119 := (e.reads ((c.a.topic ix)) (.inr (.inl fit119)))
  have get119 : peek t.mem ((c.a.topic ix)) = v := by
    rw [readView]
    exact val110
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 in6 ok119 get119
  let path : List (Fin 239) := [119]
  have run : Located c.base t path ∧ trace t path = (checkRowEvents c ix) ∧ (∀ o ∈ (checkRowEvents c ix), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok119,get119]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok119,get119]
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
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok119,get119]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok119,get119] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      checkRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6,ok119,get119]


theorem advanceRow (e : Boundary rights c s)
    (h : At c s t (c.base+624))
    (in4 : t.regs.r8 = x)
    (in5 : t.regs.r9 = y)
    (in6 : t.regs.r10 = v) :
    ∃ u, Segment rights c.base t (advanceRowEvents c) u ∧ At c s u (c.base+639) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.r8 = (x + 1) ∧
      u.regs.r9 = (y + 456) ∧
      u.regs.r10 = (v - 1) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in4 in5 in6
  let path : List (Fin 239) := [122, 123, 124]
  have run : Located c.base t path ∧ trace t path = (advanceRowEvents c) ∧ (∀ o ∈ (advanceRowEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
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
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,ShellSize.X86_64.multiplied,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      advanceRowEvents,
      h.ipAt,h.stack,h.live,image,in4,in5,in6]


end Libp2p.RpcSub.X86_64
