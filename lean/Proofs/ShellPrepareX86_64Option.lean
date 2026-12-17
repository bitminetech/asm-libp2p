import Proofs.ShellPrepareX86_64Second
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


structure Waiting (s u : Cpu) : Prop where
  stack : u.regs.rsp = link s
  kept : Retained s u
  saved : Saved s u.mem

def optionCall : List (Fin 32) := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

theorem issue (e : Boundary r b s) (h : Returned b s false 0 v) :
    ∃ u, Single r b v (incoming b s) u ∧ Ready r b u (fd s) (requestPtr s) ∧ Waiting s u := by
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
  have read := e.args (requestPtr s) (by simp [inputs])
  have sock := source e h.saved.1 (p:=requestPtr s) (by simp [inputs])
  have target := e.apiTarget
  have retOk : (pushed s v.mem (b+104)).readSize .q (link s) = b+104 := readStored _ _ _
  simp [pushed,api,frame,link,requestPtr,word,BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target read sock
  have all : ∃ u, Single r b v (incoming b s) u ∧ u.rip = api b ∧ u.ms = none ∧ Retained s u ∧
      u.regs.rsp = link s ∧ u.mem = pushed s v.mem (b+104) ∧ u.regs.rdi = fd s ∧
      u.regs.rsi = 65535 ∧ u.regs.rdx = 4130 ∧ u.regs.rcx = requestPtr s+32 ∧
      u.regs.r8 = 4 ∧ ret u = b+104 := by
    apply execute e (xs:=optionCall)
    simp [optionCall,incoming,checkSecond,sendOption,Retained,pushed,fd,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,ShellFcntl.X86_64.socketPtr,ShellFcntl.X86_64.commandPtr,ShellFcntl.X86_64.valuePtr,ShellFcntl.X86_64.output,ShellFcntl.X86_64.ret,stack,pc,live,im,r0,r1,r2,arg,dst,out,wr,a0,a1,a2,a3,a4,a5,a6,a7,a8,Cc.eval,Flags.logic,Flags.fromResult,
      retOk,target,read,sock,Value.trunc,Size.mask]
  obtain ⟨u,g,atApi,run,keep',sp,mem,sock',level,name,addr,size,ret⟩ := all
  have saved : Saved s u.mem := by rw [mem];exact h.saved.push e _
  refine ⟨u,g,⟨atApi,run,?_,?_,sock',level,name,addr,size,?_,e.optionRead,?_,ret⟩,sp,keep',saved⟩
  · have st := e.stackExtent
    have ht := e.alignedStack
    have z : link s = s.regs.rsp-32 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rw [sp,z,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];change 32 ≤ _;omega)]
    change (s.regs.rsp.toNat-32) % 16 = 8
    omega
  · rw [atApi];exact e.apiCode
  · rw [source e saved.1 (by simp [inputs])];exact e.commands.2.2.2
  · rw [sp];exact (e.stack _ (by simp)).1

end Libp2p.ShellPrepare.X86_64
