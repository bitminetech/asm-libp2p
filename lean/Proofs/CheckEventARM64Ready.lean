import Proofs.CheckEventARM64Enter

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {s t u : State}

variable {x : State}

def Ready (c : Call) (s x t : State) (v : Word) :=
  t.pc = c.resume ∧ t.status = .Running ∧ t.sp = c.frame ∧ t.readReg64 .x0 = v ∧
  Same c s t.mem ∧ t.mem = x.mem ∧ ambient t = ambient x ∧
  ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = x.readReg64 (.gpr j)

theorem invalid (_e : Boundary c s) (h : AtGate c s x t .bad) :
    ∃ u, Segment c.base t (invalidEvents c) u ∧ Ready c s x u 2 := by
  have pc : t.pc = c.base+1224 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 314) := [306,307]
  have run : Located c.base t path ∧ trace c.base t path = invalidEvents c := by
    simp [path,trace,Located,invalidEvents,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,pc,live,sp,img]
  let u := roll c.base t path
  have seg : Segment c.base t (invalidEvents c) u := by
    rw [← run.2];exact run.1.run
  refine ⟨u,seg,?_,live,sp,?_,h.fixed.same,h.fixed.memory,?_,?_⟩
  · rfl
  · rfl
  · exact h.fixed.keep.1
  · intro j hj _
    have ne : j ≠ 0#5 := by intro eq;subst j;contradiction
    have eq := h.fixed.keep.2 j hj
    simpa [u,path,roll,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ne] using eq

theorem accept (_e : Boundary c s) (h : AtGate c s x t .ok) :
    ∃ u, Segment c.base t (acceptEvents c) u ∧ Ready c s x u 0 := by
  have pc : t.pc = c.base+1232 := h.pc
  have live := h.fixed.active
  have sp := h.fixed.stack
  have img := h.fixed.loaded
  let path : List (Fin 314) := [308,309]
  have run : Located c.base t path ∧ trace c.base t path = acceptEvents c := by
    simp [path,trace,Located,acceptEvents,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,pc,live,sp,img]
  let u := roll c.base t path
  have seg : Segment c.base t (acceptEvents c) u := by
    rw [← run.2];exact run.1.run
  refine ⟨u,seg,?_,live,sp,?_,h.fixed.same,h.fixed.memory,?_,?_⟩
  · rfl
  · rfl
  · exact h.fixed.keep.1
  · intro j hj _
    have ne : j ≠ 0#5 := by intro eq;subst j;contradiction
    have eq := h.fixed.keep.2 j hj
    simpa [u,path,roll,r64,address,State.setPC,State.setMem,State.writeReg64,RegFile.write,State.readReg64,RegFile.read,
      Reg.x0,Reg.x1,Reg.x2,Reg.x29,Reg.lr,word,BitVec.add_assoc,peek,poke,imageAt,ne] using eq


end Libp2p.CheckEvent.ARM64
