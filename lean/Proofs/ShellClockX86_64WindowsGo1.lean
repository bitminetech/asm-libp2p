import Proofs.ShellClockX86_64WindowsGo0
namespace Libp2p.ShellClock.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem go1 (e : Boundary r b s) (h : Back b s 0 v)
    (rc : v.regs.rax = q.first) (branch : ¬LowZero q.first)
     :
    ∃ u, Single r b v (go1Trace b s) u ∧
      (Dispatch b s 1 u ∧ u.mem = (v.mem).writeSize .q (link s) (resume b 1)) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have target := e.apiTarget 1 (by decide)
  have lnk := e.linkW
  have spill := safe.spill e
  have sr := e.spillR
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link] at ip stk rc target lnk spill sr
  apply execute e (xs:=go1Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg1]
  simp -implicitDefEqProofs [go1Path,go1Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,readStored,ip,stk,rc,target,lnk,spill,sr]

end Libp2p.ShellClock.X86_64.Windows
