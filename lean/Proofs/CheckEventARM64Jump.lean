import Proofs.CheckEventARM64Ready
import Proofs.CheckEventAddress

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State}

structure Sent (c : Call) (s x t : State) : Prop where
  pc : t.pc = c.addr
  active : t.status = .Running
  ptr : t.readReg64 .x0 = c.a.input+24
  sp : t.sp = c.frame
  link : t.readReg64 .lr = c.resume
  same : Same c s t.mem
  mem : t.mem = x.mem
  amb : ambient t = ambient x
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = x.readReg64 (.gpr j)

theorem delegate (_e : Boundary c s) (h : AtGate c s x t .address) :
    ∃ u, Segment c.base t (delegateEvents c) u ∧ Sent c s x u := by
  have pc : t.pc = c.base+1240 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 314) := [310,311]
  have run : Located c.base t path ∧ trace c.base t path = delegateEvents c := by
    simp [path,trace,Located,delegateEvents,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,pc,live,sp,img]
  let u := roll c.base t path
  have seg : Segment c.base t (delegateEvents c) u := by
    rw [← run.2];exact run.1.run
  have arg : t.readReg64 .x0 = c.a.input := h.values
  refine ⟨u,seg,rfl,live,?_,sp,rfl,h.fixed.same,h.fixed.memory,h.fixed.keep.1,?_⟩
  · exact congrArg (· + 24) arg
  · intro j hj hi
    have ne : j ≠ 0#5 := by intro eq;subst j;contradiction
    have nl : j ≠ 30#5 := by intro eq;subst j;contradiction
    simpa [u,path,roll,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ne,nl] using h.fixed.keep.2 j hj

end Libp2p.CheckEvent.ARM64
