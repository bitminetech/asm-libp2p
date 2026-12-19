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

theorem emptyYes (e : Boundary rights c s) (h : At c s t (c.base+62))
    (in3 : t.regs.rcx = x) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment rights c.base t (emptyEvents c) u ∧ At c s u (c.base+472) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = t.regs.rdi ∧
      u.regs.r8 = t.regs.r8 := by
  have image := loaded e h.frame
  have goal := e.target 472 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 ok goal
  let path : List (Fin 213) := [13, 14]
  have run : Located c.base t path ∧ trace t path = (emptyEvents c) ∧ (∀ o ∈ (emptyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]

theorem emptyNo (e : Boundary rights c s) (h : At c s t (c.base+62))
    (in3 : t.regs.rcx = x) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment rights c.base t (emptyEvents c) u ∧ At c s u (c.base+72) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = t.regs.rdi ∧
      u.regs.rcx = t.regs.rcx ∧
      u.regs.r8 = t.regs.r8 := by
  have image := loaded e h.frame
  have goal := e.target 472 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in3 ok goal
  let path : List (Fin 213) := [13, 14]
  have run : Located c.base t path ∧ trace t path = (emptyEvents c) ∧ (∀ o ∈ (emptyEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      emptyEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in3,ok,goal]

theorem lastLinkYes (e : Boundary rights c s) (h : At c s t (c.base+322))
    (in7 : t.regs.r11 = x) (ok : x = 18446744073709551615#64) :
    ∃ u, Segment rights c.base t (lastLinkEvents c) u ∧ At c s u (c.base+351) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = t.regs.rdi ∧
      u.regs.rcx = t.regs.rcx := by
  have image := loaded e h.frame
  have goal := e.target 351 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in7 ok goal
  let path : List (Fin 213) := [57, 58]
  have run : Located c.base t path ∧ trace t path = (lastLinkEvents c) ∧ (∀ o ∈ (lastLinkEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]

theorem lastLinkNo (e : Boundary rights c s) (h : At c s t (c.base+322))
    (in7 : t.regs.r11 = x) (ok : x ≠ 18446744073709551615#64) :
    ∃ u, Segment rights c.base t (lastLinkEvents c) u ∧ At c s u (c.base+328) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = t.regs.rdi ∧
      u.regs.rcx = t.regs.rcx ∧
      u.regs.r9 = t.regs.r9 ∧
      u.regs.r11 = t.regs.r11 := by
  have image := loaded e h.frame
  have goal := e.target 351 (by decide)
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in7 ok goal
  let path : List (Fin 213) := [57, 58]
  have run : Located c.base t path ∧ trace t path = (lastLinkEvents c) ∧ (∀ o ∈ (lastLinkEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      lastLinkEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,
      image,h.ipAt,h.stack,h.live,in7,ok,goal]


end Libp2p.ConnTeardown.X86_64
