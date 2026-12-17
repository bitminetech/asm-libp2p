import Proofs.ShellFcntlX86_64Memory
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellFcntl.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

structure Sent (b : Val) (s u : Cpu) : Prop where
  kept : Kept s u
  stack : u.regs.rsp = link s
  memory : u.mem = pushed b s
  resume : ret u = b+24

theorem geometry (e : Boundary r b s) :
    (link s).toNat % 16 = 8 ∧ (link s).toNat + 16 ≤ 2^64 := by
  have h := e.stackExtent
  have m := e.alignedStack
  have z := s.regs.rsp.isLt
  have eq : link s = s.regs.rsp - 16 := by simp [link,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rw [eq,BitVec.toNat_sub_of_le (by rw [BitVec.le_def];exact h)]
  change (s.regs.rsp.toNat - 16) % 16 = 8 ∧ s.regs.rsp.toNat - 16 + 16 ≤ 2^64
  omega

def outbound : List (Fin 13) := [0,1,2,3,4,5,6]

theorem send (e : Boundary r b s) :
    ∃ u, Segment r b s (before b s) u ∧ Ready r b u (initial s) ∧ Sent b s u := by
  have retOk : (pushed b s).readSize .q (link s) = b+24 := readStored _ _ _
  have target := e.apiTarget
  have im := loaded e (broad (stable1 s))
  have fd := source e (stable1 s) (p:=socketPtr s) (by simp)
  have cmd := source e (stable1 s) (p:=commandPtr s) (by simp)
  have value := source e (stable1 s) (p:=valuePtr s) (by simp)
  simp [pushed,saved,socketPtr,commandPtr,valuePtr,output,link,frame,api,
    BitVec.sub_eq_add_neg,BitVec.add_assoc] at retOk target im fd cmd value
  let u := roll s outbound
  have all : Located b s outbound ∧ trace s outbound = before b s ∧
      u.rip = api b ∧ u.ms = none ∧ Kept s u ∧ u.regs.rdi = (initial s).descriptor ∧
      u.regs.rsi = (initial s).command ∧ u.regs.rdx = (initial s).value ∧ u.regs.rax = 0 ∧
      u.regs.rsp = link s ∧ u.mem = pushed b s ∧ ret u = b+24 := by
    simp [u,outbound,before,pushed,saved,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,socketPtr,commandPtr,valuePtr,output,initial,request,ret,word,api,BitVec.sub_eq_add_neg,
      e.entry,e.live,e.codeImage,im,fd,cmd,value,retOk,target]
  obtain ⟨located,tr,pc,live,kept,desc,c,val,zero,sp,mem,resume⟩ := all
  refine ⟨u,?_,⟨pc,live,?_,?_,?_,desc,c,⟨val,zero⟩,e.command,?_,resume⟩,kept,sp,mem,resume⟩
  · rw [← tr]
    apply located.run e.code
    rw [tr]
    simp [before,permits,e.socketR,e.commandR,e.valueR,e.nativeStack.2,e.slot.2]
  · rw [pc];exact e.apiCode
  · rw [sp];exact (geometry e).1
  · rw [sp];exact (geometry e).2
  · rw [sp];exact e.nativeStack.1

end Libp2p.ShellFcntl.X86_64
