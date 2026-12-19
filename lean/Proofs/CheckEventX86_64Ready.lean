import Proofs.CheckEventX86_64Enter

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu}

def Ready (c : Call) (s x t : Cpu) (v : Word) :=
  t.rip = c.resume ∧ t.ms = none ∧ t.regs.rsp = c.frame ∧ t.regs.rax = v ∧
  Same c s t.mem ∧ saved t = saved x

theorem invalid (e : Boundary r c s) (h : AtGate c s x t .bad) :
    ∃ u, Segment r c.base t (invalidEvents c) u ∧ Ready c s x u 2 := by
  have pc : t.rip = c.base+1349 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 323) := [315,316]
  have jump := e.target 1372 (by decide)
  have wr := e.writes (c.frame-8) rfl
  simp [word] at jump wr
  have run : Located c.base t path ∧ trace t path = invalidEvents c ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path,trace,Located,invalidEvents,permits,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,live,sp,img,jump,wr]
  let u := roll t path
  have seg : Segment r c.base t (invalidEvents c) u := by
    rw [← run.2.1];exact run.1.run e.rightsCode run.2.2
  have same : Same c s t.mem := by rw [h.fixed.same];exact Same.refl _ _
  refine ⟨u,seg,?_,live,sp,?_,same,h.fixed.keep⟩
  all_goals simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,Call.resume]
  all_goals rfl

theorem accept (e : Boundary r c s) (h : AtGate c s x t .ok) :
    ∃ u, Segment r c.base t (acceptEvents c) u ∧ Ready c s x u 0 := by
  have pc : t.rip = c.base+1356 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 323) := [317,318]
  have jump := e.target 1372 (by decide)
  have wr := e.writes (c.frame-8) rfl
  simp [word] at jump wr
  have run : Located c.base t path ∧ trace t path = acceptEvents c ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path,trace,Located,acceptEvents,permits,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,live,sp,img,jump,wr]
  let u := roll t path
  have seg : Segment r c.base t (acceptEvents c) u := by
    rw [← run.2.1];exact run.1.run e.rightsCode run.2.2
  have same : Same c s t.mem := by rw [h.fixed.same];exact Same.refl _ _
  refine ⟨u,seg,?_,live,sp,?_,same,h.fixed.keep⟩
  all_goals simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,Call.resume]
  all_goals rfl


end Libp2p.CheckEvent.X86_64
