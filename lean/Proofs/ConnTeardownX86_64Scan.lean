import Models.ConnTeardownX86_64Events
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

theorem readHead (e : Boundary rights c s)
    (h : At c s t (c.base+42))
    (val12 : (view t.mem).read64 (c.a.connection+1520) = x) :
    ∃ u, Segment rights c.base t (readHeadEvents c) u ∧ At c s u (c.base+62) ∧
      (view u.mem) = (view t.mem) ∧
      u.regs.rdi = c.a.state ∧
      u.regs.rcx = x ∧
      u.regs.r8 = c.a.connection := by
  have addr : word (conn c.a.q) + c.a.state = c.a.connection := BitVec.add_comm _ _
  have image := loaded e h.frame
  have ok9 := (e.reads (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have get9 : peek t.mem (c.frame+16) = c.a.state := by
    rw [readView]
    exact h.saved.state
  have ok10 := (e.reads (c.frame+48) (.inl ⟨48,by decide,by decide,by decide,rfl⟩))
  have get10 : peek t.mem (c.frame+48) = word (conn c.a.q) := by
    rw [readView]
    exact h.saved.offset
  have ok12 := (e.reads (c.a.connection+1520) (.inr (.inl (.connField 1520 (by decide) (by decide)))))
  have get12 : peek t.mem (c.a.connection+1520) = x := by
    rw [readView]
    exact val12
  simp [word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at image ok9 get9 ok10 get10 ok12 get12
  let path : List (Fin 213) := [9, 10, 11, 12]
  have run : Located c.base t path ∧ trace t path = (readHeadEvents c) ∧ (∀ o ∈ (readHeadEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readHeadEvents,addr,
      h.ipAt,h.stack,h.live,image,ok9,get9,ok10,get10,ok12,get12]
  let u := roll t path
  have raw : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readHeadEvents,addr,
      h.ipAt,h.stack,h.live,image,ok9,get9,ok10,get10,ok12,get12]
  have mem : (view u.mem) = (view t.mem) := by
    rw [raw]
  have saved : Slots c s (view u.mem) := by
    simp only [mem]
    exact h.saved
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [raw]; exact h.frame,?_,saved⟩,?_,?_⟩,mem,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readHeadEvents,addr,
      h.ipAt,h.stack,h.live,image,ok9,get9,ok10,get10,ok12,get12]
  · simpa [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readHeadEvents,addr,
      h.ipAt,h.stack,h.live,image,ok9,get9,ok10,get10,ok12,get12] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      plus,load,store,callEffect,shiftLeft,shiftRight,ShellSize.X86_64.multiplied,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,
      word,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      readHeadEvents,addr,
      h.ipAt,h.stack,h.live,image,ok9,get9,ok10,get10,ok12,get12]


end Libp2p.ConnTeardown.X86_64
