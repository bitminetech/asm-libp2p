import Proofs.CheckEventX86_64Ready
import Requirements.CheckEventX86_64ABI

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu} {v : Word}

theorem restore (e : Boundary r c s) (fr : Frame c s x) (h : Ready c s x t v) :
    ∃ u, Segment r c.base t (cleanupEvents c) u ∧ ABI c s u ∧ u.regs.rax = v ∧ Same c s u.mem := by
  obtain ⟨pc,live,sp,res,same,keep⟩ := h
  have img := loaded e same
  have readRet := e.reads c.stack (.inr (.inr rfl))
  have eq : t.mem.readSize .q c.stack = c.caller := by
    have k : Unchanged (view s.mem) (view t.mem) c.stack 8 :=
      fun x hx => same x (fun w => e.returnApart x w hx)
    have q := e.link
    unfold ret at q
    rw [e.sp] at q
    exact (readView t.mem _).trans (k.whole.trans ((readView s.mem _).symm.trans q))
  have back : c.frame+8#64 = c.stack := BitVec.sub_add_cancel _ _
  let path : List (Fin 323) := [321,322]
  have run : Located c.base t path ∧ trace t path = cleanupEvents c ∧ ∀ o ∈ trace t path, permits r o := by
    simp [path,trace,Located,cleanupEvents,permits,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,pc,live,sp,img,readRet,back,eq,e.resume,Call.resume]
  let u := roll t path
  have seg : Segment r c.base t (cleanupEvents c) u := by
    rw [← run.2.1];exact run.1.run e.rightsCode run.2.2
  refine ⟨u,seg,⟨?_,?_,live,keep.trans fr⟩,res,same⟩
  · rw [e.link]
    simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,sp,back,eq]
  · simp [u,path,roll,plus,load,store,callEffect,Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
      Value.uval, ShellSize.X86_64.trunc_quad, Value.writeView, saved, VarintLength.X86_64.ambient,
      word, BitVec.add_assoc,read,write,ret,peek,poke,imageAt,sp,e.sp,Call.frame,BitVec.sub_eq_add_neg]

end Libp2p.CheckEvent.X86_64
