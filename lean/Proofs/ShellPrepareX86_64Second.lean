import Proofs.ShellPrepareX86_64First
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


def again : List (Fin 32) := [7,8,9,10,11,12,13,14]

theorem another (e : Boundary r b s) (h : Returned b s true 0 v) :
    ∃ u, Single r b v (leading b s false) u ∧ AtCall b s false u := by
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
  have target := e.childTargets 0 (by decide)
  have retOk : (pushed s v.mem (b+59)).readSize .q (link s) = b+59 := readStored _ _ _
  simp [pushed,child,frame,link,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target
  have all : ∃ u, Single r b v (leading b s false) u ∧
      u.rip = child b ∧ u.ms = none ∧ Retained s u ∧
      u.regs.rsp = link s ∧ u.mem = pushed s v.mem (b+59) ∧
      ShellFcntl.X86_64.socketPtr u = requestPtr s ∧ ShellFcntl.X86_64.commandPtr u = requestPtr s+24 ∧
      ShellFcntl.X86_64.valuePtr u = requestPtr s+32 ∧ ShellFcntl.X86_64.output u = output s ∧
      ShellFcntl.X86_64.ret u = b+59 := by
    apply execute e (xs:=again)
    simp [again,leading,checkFirst,more,Retained,pushed,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,ShellFcntl.X86_64.socketPtr,ShellFcntl.X86_64.commandPtr,ShellFcntl.X86_64.valuePtr,ShellFcntl.X86_64.output,ShellFcntl.X86_64.ret,stack,pc,live,im,r0,r1,r2,arg,dst,out,wr,a0,a1,a2,a3,a4,a5,a6,a7,a8,Cc.eval,Flags.logic,Flags.fromResult,retOk,target]
  obtain ⟨u,seg,pc',live',keep',stack',mem,arg,cmd,val,dst,ret⟩ := all
  refine ⟨u,seg,pc',live',keep',stack',?_,arg,cmd,val,dst,ret⟩
  rw [mem]
  exact h.saved.push e _

end Libp2p.ShellPrepare.X86_64
