import Models.ConnCloseX86_64Events
import Proofs.PbNextX86_64Invariant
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


theorem skipPhaseYes (e : Boundary rights c s) (h : At c s t (c.base+42))
    (in5 : t.regs.r9 = x) (ok : 6#64 ≤ x) :
    ∃ u, Segment rights c.base t (skipPhaseEvents c) u ∧ At c s u (c.base+143) ∧
      (view u.mem) = (view t.mem) := by
  have image := loaded e h.frame
  have goal := e.target 143 (by decide)
  have unsigned : Value.uval .q (6#64) ≤ Value.uval .q x := by
    simp [BitVec.le_def,BitVec.lt_def,Value.uval,ShellSize.X86_64.trunc_quad] at ok ⊢ <;> omega
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 37) := [10, 11]
  have run : Located c.base t path ∧ trace t path = (skipPhaseEvents c) ∧ (∀ o ∈ (skipPhaseEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw]⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]

theorem skipPhaseNo (e : Boundary rights c s) (h : At c s t (c.base+42))
    (in5 : t.regs.r9 = x) (ok : x < 6#64) :
    ∃ u, Segment rights c.base t (skipPhaseEvents c) u ∧ At c s u (c.base+48) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = t.regs.rdi ∧
      u.regs.rsi = t.regs.rsi ∧
      u.regs.rdx = t.regs.rdx ∧
      u.regs.rcx = t.regs.rcx := by
  have image := loaded e h.frame
  have goal := e.target 143 (by decide)
  have unsigned : ¬ Value.uval .q (6#64) ≤ Value.uval .q x := by
    simp [BitVec.le_def,BitVec.lt_def,Value.uval,ShellSize.X86_64.trunc_quad] at ok ⊢ <;> omega
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in5 ok goal
  let path : List (Fin 37) := [10, 11]
  have run : Located c.base t path ∧ trace t path = (skipPhaseEvents c) ∧ (∀ o ∈ (skipPhaseEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,by rw [raw];exact h.saved⟩,?_,?_⟩,by rw [raw],?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      skipPhaseEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,unsigned,
      image,h.ipAt,h.stack,h.live,in5,ok,goal]


end Libp2p.ConnClose.X86_64
