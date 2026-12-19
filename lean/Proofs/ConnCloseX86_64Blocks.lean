import Models.ConnCloseX86_64Events
import Proofs.ConnCloseX86_64Scratch

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem select (e : Boundary rights c s)
    (h : At c s t (c.base+24))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = c.a.input)
    (in2 : t.regs.rdx = c.a.actions)
    (in3 : t.regs.rcx = c.a.now)
    (val4 : (view t.mem).read64 (c.a.input+8) = word (offset c.a.q))
    (val6 : (view t.mem).read64 (c.a.connection) = x) :
    ∃ u, Segment rights c.base t (selectEvents c) u ∧ At c s u (c.base+42) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.a.input ∧
      u.regs.rdx = c.a.actions ∧
      u.regs.rcx = c.a.now ∧
      u.regs.r9 = ((x >>> 32) - 1) := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok5 := (e.reads (c.a.input+8) (.inr (.inl .selected)))
  have get5 : peek t.mem (c.a.input+8) = word (offset c.a.q) := by
    rw [readView]
    exact val4
  have ok7 := (e.reads (c.a.connection) (.inr (.inl .header)))
  have get7 : peek t.mem (c.a.connection) = x := by
    rw [readView]
    exact val6
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in2 in3 ok5 get5 ok7 get7
  let path : List (Fin 37) := [5, 6, 7, 8, 9]
  have run : Located c.base t path ∧ trace t path = (selectEvents c) ∧ (∀ o ∈ (selectEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in2,in3,ok5,get5,ok7,get7]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in2,in3,ok5,get5,ok7,get7]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in2,in3,ok5,get5,ok7,get7]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in2,in3,ok5,get5,ok7,get7] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      selectEvents,addr,
      h.ipAt,h.stack,h.live,image,in0,in1,in2,in3,ok5,get5,ok7,get7]


theorem getSlot (e : Boundary rights c s)
    (h : At c s t (c.base+53))
    (val14 : (view t.mem).read64 ((c.a.input + 8)) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (getSlotEvents c) u ∧ At c s u (c.base+73) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = (c.a.input + 8) ∧
      u.regs.r8 = c.a.connection := by
  have addr : word (offset c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok13 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get13 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok14 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get14 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok16 := (e.reads ((c.a.input + 8)) (.inr (.inl .selected)))
  have get16 : peek t.mem ((c.a.input + 8)) = word (offset c.a.q) := by
    rw [readView]
    exact val14
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok13 get13 ok14 get14 ok16 get16
  let path : List (Fin 37) := [13, 14, 15, 16, 17]
  have run : Located c.base t path ∧ trace t path = (getSlotEvents c) ∧ (∀ o ∈ (getSlotEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,ok13,get13,ok14,get14,ok16,get16]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,ok13,get13,ok14,get14,ok16,get16]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,ok13,get13,ok14,get14,ok16,get16]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,ok13,get13,ok14,get14,ok16,get16] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      getSlotEvents,addr,
      h.ipAt,h.stack,h.live,image,ok13,get13,ok14,get14,ok16,get16]


theorem readGen (e : Boundary rights c s)
    (h : At c s t (c.base+73))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = (c.a.input + 8))
    (in4 : t.regs.r8 = c.a.connection)
    (val16 : (view t.mem).read64 (c.a.connection) = x) :
    ∃ u, Segment rights c.base t (readGenEvents c) u ∧ At c s u (c.base+84) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = (c.a.input + 8) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = ((x <<< 32) >>> 32) := by
  have image := loaded e h.frame
  have ok18 := (e.reads (c.a.connection) (.inr (.inl .header)))
  have get18 : peek t.mem (c.a.connection) = x := by
    rw [readView]
    exact val16
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in4 ok18 get18
  let path : List (Fin 37) := [18, 19, 20]
  have run : Located c.base t path ∧ trace t path = (readGenEvents c) ∧ (∀ o ∈ (readGenEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readGenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,ok18,get18]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readGenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,ok18,get18]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readGenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,ok18,get18]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readGenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,ok18,get18] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readGenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,ok18,get18]


theorem seven (e : Boundary rights c s)
    (h : At c s t (c.base+84))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = (c.a.input + 8))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = x) :
    ∃ u, Segment rights c.base t (sevenEvents c) u ∧ At c s u (c.base+91) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = (c.a.input + 8) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = x ∧
      u.regs.r10 = (7#64) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in4 in5
  let path : List (Fin 37) := [21]
  have run : Located c.base t path ∧ trace t path = (sevenEvents c) ∧ (∀ o ∈ (sevenEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sevenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sevenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sevenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sevenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      sevenEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5]


theorem prepareMark (e : Boundary rights c s)
    (h : At c s t (c.base+91))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = (c.a.input + 8))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = x)
    (in6 : t.regs.r10 = y) :
    ∃ u, Segment rights c.base t (prepareMarkEvents c) u ∧ At c s u (c.base+98) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = (c.a.input + 8) ∧
      u.regs.r8 = c.a.connection ∧
      u.regs.r9 = (x + (y <<< 32)) := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in1 in4 in5 in6
  let path : List (Fin 37) := [22, 23]
  have run : Located c.base t path ∧ trace t path = (prepareMarkEvents c) ∧ (∀ o ∈ (prepareMarkEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareMarkEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareMarkEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareMarkEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareMarkEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareMarkEvents,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,in6]


theorem mark (e : Boundary rights c s)
    (h : At c s t (c.base+98))
    (in0 : t.regs.rdi = c.a.state)
    (in1 : t.regs.rsi = (c.a.input + 8))
    (in4 : t.regs.r8 = c.a.connection)
    (in5 : t.regs.r9 = x) :
    ∃ u, Segment rights c.base t (markEvents c) u ∧ At c s u (c.base+106) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.connection) (x)) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = (c.a.input + 8) ∧
      u.regs.rdx = c.frame+48 := by
  have image := loaded e h.frame
  have ok24 := (e.writes (c.a.connection) (.inr .header))
  let m24 := poke t.mem (c.a.connection) (x)
  have fr24 : Same c s m24 := Same.writeAt e h.frame (.inr .header) _
  have image24 := loaded e fr24
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,m24] at image in0 in1 in4 in5 ok24 image24
  let path : List (Fin 37) := [24, 25]
  have run : Located c.base t path ∧ trace t path = (markEvents c) ∧ (∀ o ∈ (markEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m24,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok24,image24]
  let u := roll t path
  have raw : u.mem = m24 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m24,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok24,image24]
  have mem : (view u.mem) = ((view t.mem).write64 (c.a.connection) (x)) := by
    rw [raw]
    simp only [m24,writeView]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    apply h.saved.retain
    intro j lo hi al
    symm
    exact (Unchanged.whole (p:=c.frame+word j) (keepStore _ _ (p:=c.a.connection)
      (fun y hx hy => e.stackApart y (e.slot _ ⟨j,lo,by omega,al,rfl⟩ y hy)
        (Args.writesData (Args.edit e.geometry .header hx))))).symm
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact fr24,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m24,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok24,image24]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m24,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok24,image24] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      markEvents,m24,
      h.ipAt,h.stack,h.live,image,in0,in1,in4,in5,ok24,image24]


theorem notifyArgs (e : Boundary rights c s)
    (h : At c s t (c.base+111))
    (val27 : (view t.mem).read64 (c.a.input+8) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (notifyArgsEvents c) u ∧ At c s u (c.base+138) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.connection ∧
      u.regs.rsi = c.a.actions ∧
      u.regs.rdx = c.frame+48 := by
  have addr : c.a.state + word (offset c.a.q) = c.a.connection := rfl
  have image := loaded e h.frame
  have ok27 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get27 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok28 := (e.reads (c.frame+56) (.inl ⟨56,by decide,by decide,by decide,rfl⟩))
  have get28 : peek t.mem (c.frame+56) = c.a.input := by
    rw [readView]
    exact h.saved.input
  have ok29 := (e.reads (c.a.input+8) (.inr (.inl .selected)))
  have get29 : peek t.mem (c.a.input+8) = word (offset c.a.q) := by
    rw [readView]
    exact val27
  have ok31 := (e.reads (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have get31 : peek t.mem (c.frame+24) = c.a.actions := by
    rw [readView]
    exact h.saved.actions
  simp [word] at addr
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok27 get27 ok28 get28 ok29 get29 ok31 get31
  let path : List (Fin 37) := [27, 28, 29, 30, 31, 32]
  have run : Located c.base t path ∧ trace t path = (notifyArgsEvents c) ∧ (∀ o ∈ (notifyArgsEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,addr,
      h.ipAt,h.stack,h.live,image,ok27,get27,ok28,get28,ok29,get29,ok31,get31]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,addr,
      h.ipAt,h.stack,h.live,image,ok27,get27,ok28,get28,ok29,get29,ok31,get31]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,addr,
      h.ipAt,h.stack,h.live,image,ok27,get27,ok28,get28,ok29,get29,ok31,get31]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,addr,
      h.ipAt,h.stack,h.live,image,ok27,get27,ok28,get28,ok29,get29,ok31,get31] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      notifyArgsEvents,addr,
      h.ipAt,h.stack,h.live,image,ok27,get27,ok28,get28,ok29,get29,ok31,get31]


end Libp2p.ConnClose.X86_64
