import Proofs.ShellPrepareX86_64Exit
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


theorem failure (e : Boundary r b s) (h : Returned b s first rc v) (nz : rc ≠ 0) :
    ∃ u, Single r b v (if first then checkFirst b s else checkSecond b s) u ∧ Closing b s rc u := by
  have ne : rc.setWidth 64 ≠ 0#64 := by
    intro eq
    apply nz
    simpa using congrArg (BitVec.setWidth 32) eq
  have im := loaded e h.saved.1
  have stack := h.stack
  have pc := h.pc
  have live := h.live
  have r0 := (e.stack (frame s) (by simp)).1
  have r1 := (e.stack (frame s+8) (by simp)).1
  have r2 := e.outR
  have arg := h.saved.2.1
  have dst := h.saved.2.2
  have out := h.result
  have wr := (e.stack (link s) (by simp)).2
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := h.kept
  simp [frame,link,requestPtr,output,resume,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    at stack pc r0 r1 r2 arg dst out wr
  have target : canonical (b+114#64) = true := e.targets 114 (by decide)
  have all : ∃ u, Single r b v (if first then checkFirst b s else checkSecond b s) u ∧
      u.rip = b+114 ∧ u.ms = none ∧ u.regs.rsp = frame s ∧ Retained s u ∧ u.mem = v.mem := by
    cases first <;> simp at pc
    · apply execute e (xs:=[15,16,17,18,19])
      simp [checkSecond,Retained,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,stack,pc,live,im,r0,r1,r2,arg,dst,out,wr,a0,a1,a2,a3,a4,a5,a6,a7,a8,Cc.eval,Flags.logic,Flags.fromResult,ne,target]
    · apply execute e (xs:=[7,8,9,10,11])
      simp [checkFirst,Retained,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,stack,pc,live,im,r0,r1,r2,arg,dst,out,wr,a0,a1,a2,a3,a4,a5,a6,a7,a8,Cc.eval,Flags.logic,Flags.fromResult,ne,target]
  obtain ⟨u,g,p,l,st,k,m⟩ := all
  exact ⟨u,g,p,l,st,k,m.symm ▸ h.saved,by rw [m];exact h.result⟩

end Libp2p.ShellPrepare.X86_64
