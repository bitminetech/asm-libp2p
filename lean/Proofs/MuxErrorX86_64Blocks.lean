import Models.MuxErrorX86_64Events
import Proofs.MuxErrorX86_64Scratch

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem prepare (e : Boundary rights c s)
    (h : At c s t (c.base+24))
    (in0 : t.regs.rdi = c.a.state)
    (in2 : t.regs.rdx = c.a.actions)
    (in3 : t.regs.rcx = c.a.now) :
    ∃ u, Segment rights c.base t (prepareEvents c) u ∧ At c s u (c.base+29) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rsi = c.frame+16 ∧
      u.regs.rdx = c.a.actions ∧
      u.regs.rcx = c.a.now := by
  have image := loaded e h.frame
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image in0 in2 in3
  let path : List (Fin 10) := [5]
  have run : Located c.base t path ∧ trace t path = (prepareEvents c) ∧ (∀ o ∈ (prepareEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareEvents,
      h.ipAt,h.stack,h.live,image,in0,in2,in3]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareEvents,
      h.ipAt,h.stack,h.live,image,in0,in2,in3]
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
      prepareEvents,
      h.ipAt,h.stack,h.live,image,in0,in2,in3]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareEvents,
      h.ipAt,h.stack,h.live,image,in0,in2,in3] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,shiftRight,shiftLeft,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      prepareEvents,
      h.ipAt,h.stack,h.live,image,in0,in2,in3]


end Libp2p.MuxError.X86_64
