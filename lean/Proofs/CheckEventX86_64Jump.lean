import Proofs.CheckEventX86_64Ready
import Proofs.CheckEventAddress

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu}

structure Sent (c : Call) (s x t : Cpu) : Prop where
  pc : t.rip = c.addr
  active : t.ms = none
  ptr : t.regs.rdi = c.a.input+24
  sp : t.regs.rsp = c.frame-8
  link : t.mem.readSize .q t.regs.rsp = c.resume
  same : Same c s t.mem
  keep : saved t = saved x

theorem delegate (e : Boundary r c s) (h : AtGate c s x t .address) :
    ∃ u, Segment r c.base t (delegateEvents c) u ∧ Sent c s x u := by
  have pc : t.rip = c.base+1363 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 323) := [319,320]
  have jump := e.target 1392 (by decide)
  have wr := e.writes (c.frame-8) rfl
  simp [word] at jump wr
  have run : Located c.base t path ∧ trace t path = delegateEvents c ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path,trace,Located,delegateEvents,permits,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,live,sp,img,jump,wr]
  let u := roll t path
  have seg : Segment r c.base t (delegateEvents c) u := by
    rw [← run.2.1];exact run.1.run e.rightsCode run.2.2
  have arg : t.regs.rdi = c.a.input := h.values
  have same : Same c s t.mem := by rw [h.fixed.same];exact Same.refl _ _
  have mem : u.mem = poke t.mem (c.frame-8) c.resume := by
    simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,sp,Call.resume]
  have stack : u.regs.rsp = c.frame-8 := by
    simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,sp]
  refine ⟨u,seg,?_,live,?_,stack,?_,?_,h.fixed.keep⟩
  · simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,Call.addr]
  · simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,arg]
  · rw [mem,stack];exact localRead _ _ _
  · rw [mem];exact Same.writeAt e same rfl _

end Libp2p.CheckEvent.X86_64
