import Models.CheckEventX86_64Frame
import Proofs.CheckEventX86_64View
import Proofs.CheckEventX86_64Keys

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

def Frame (_c : Call) (s t : Cpu) := saved t = saved s

theorem enter (e : Boundary r c s) :
    ∃ t, Segment r c.base s (setupEvents c) t ∧ AtGate c s t t .g0 ∧ Frame c s t := by
  let path : List (Fin 323) := [0]
  have run : Located c.base s path ∧ trace s path = setupEvents c ∧ ∀ o ∈ trace s path, permits r o := by
    have img : ImageLoaded c.base s.mem := e.code
    simp [path,trace,Located,setupEvents,permits,e.start,e.live,img]
  let t := roll s path
  have seg : Segment r c.base s (setupEvents c) t := by
    rw [← run.2.1]; exact run.1.run e.rightsCode run.2.2
  refine ⟨t,seg,⟨⟨?_,?_,rfl,rfl,e.code,e.inputs,rfl⟩,?_,?_⟩,rfl⟩
  all_goals simp [t,roll,path,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,e.start,e.live,e.sp,Call.frame,e.input,e.bound,e.state]

end Libp2p.CheckEvent.X86_64
