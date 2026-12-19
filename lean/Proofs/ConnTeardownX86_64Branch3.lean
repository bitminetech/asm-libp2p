import Models.ConnTeardownX86_64Events
import Proofs.PbNextX86_64Invariant
import Proofs.ConnTeardownX86_64Scratch
import Proofs.ConnTeardownX86_64Facts

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem inboundYes (e : Boundary rights c s) (h : At c s t (c.base+826))
    (in5 : t.regs.r9 = x) (ok : x = 0#64) :
    ∃ u, Segment rights c.base t (inboundEvents c) u ∧ At c s u (c.base+957) ∧
      (view u.mem) = (view t.mem) := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 213) := [165, 166]
  have run : Located c.base t path ∧ trace t path = (inboundEvents c) ∧ (∀ o ∈ (inboundEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]

theorem inboundNo (e : Boundary rights c s) (h : At c s t (c.base+826))
    (in5 : t.regs.r9 = x) (ok : x ≠ 0#64) :
    ∃ u, Segment rights c.base t (inboundEvents c) u ∧ At c s u (c.base+832) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = t.regs.rcx ∧
      u.regs.r8 = t.regs.r8 := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 213) := [165, 166]
  have run : Located c.base t path ∧ trace t path = (inboundEvents c) ∧ (∀ o ∈ (inboundEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      inboundEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]

theorem alreadyYes (e : Boundary rights c s) (h : At c s t (c.base+842))
    (in5 : t.regs.r9 = x) (ok : x ≠ 0#64) :
    ∃ u, Segment rights c.base t (alreadyEvents c) u ∧ At c s u (c.base+957) ∧
      (view u.mem) = (view t.mem) := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 213) := [169, 170]
  have run : Located c.base t path ∧ trace t path = (alreadyEvents c) ∧ (∀ o ∈ (alreadyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]

theorem alreadyNo (e : Boundary rights c s) (h : At c s t (c.base+842))
    (in5 : t.regs.r9 = x) (ok : x = 0#64) :
    ∃ u, Segment rights c.base t (alreadyEvents c) u ∧ At c s u (c.base+848) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rcx = t.regs.rcx ∧
      u.regs.r8 = t.regs.r8 := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 213) := [169, 170]
  have run : Located c.base t path ∧ trace t path = (alreadyEvents c) ∧ (∀ o ∈ (alreadyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      alreadyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]

theorem fullYes (e : Boundary rights c s) (h : At c s t (c.base+898))
    (instatus : t.regs.rax = x) (ok : x ≠ 0#64) :
    ∃ u, Segment rights c.base t (fullEvents c) u ∧ At c s u (c.base+957) ∧
      (view u.mem) = (view t.mem) := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image instatus ok goal
  let path : List (Fin 213) := [180, 181]
  have run : Located c.base t path ∧ trace t path = (fullEvents c) ∧ (∀ o ∈ (fullEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]

theorem fullNo (e : Boundary rights c s) (h : At c s t (c.base+898))
    (instatus : t.regs.rax = x) (ok : x = 0#64) :
    ∃ u, Segment rights c.base t (fullEvents c) u ∧ At c s u (c.base+904) ∧
      (view u.mem) = (view t.mem) := by
  have image := loaded e h.frame
  have goal := e.target 957 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image instatus ok goal
  let path : List (Fin 213) := [180, 181]
  have run : Located c.base t path ∧ trace t path = (fullEvents c) ∧ (∀ o ∈ (fullEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      fullEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,instatus,ok,goal]


end Libp2p.ConnTeardown.X86_64
