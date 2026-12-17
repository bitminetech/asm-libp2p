import Proofs.ShellClockX86_64MacOSGo0
namespace Libp2p.ShellClock.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}

theorem go2 (e : Boundary r b s) (h : Back b s 1 v)
    (rc : v.regs.rax = q.second) (branch : q.second ≠ 0)
     :
    ∃ u, Single r b v (go2Trace b s) u ∧
      (Dispatch b s 2 u ∧ u.mem = ((v.mem.writeSize .q (entry s+48) (darwinUnix q.second))).writeSize .q (link s) (resume b 2)) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have target := e.apiTarget 2 (by decide)
  have lnk := e.linkW
  have spill := safe.spill e
  have sr := e.spillR
  have h48 := safe.write 48 (by decide) (darwinUnix q.second)
  have im48 := loaded e h48.st
  have wr48 := e.write 48 (by decide)
  have n1000 (v : Word) : Value.divPairU .q 0#64 v 1000#64 = some (v/1000#64, word (v.toNat % 1000)) := narrowFixed v 1000 (by decide)
  have n10000000 (v : Word) : Value.divPairU .q 0#64 v 10000000#64 = some (v/10000000#64, word (v.toNat % 10000000)) := narrowFixed v 10000000 (by decide)
  have n1000000000 (v : Word) : Value.divPairU .q 0#64 v 1000000000#64 = some (v/1000000000#64, word (v.toNat % 1000000000)) := narrowFixed v 1000000000 (by decide)
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link] at ip stk rc target lnk spill sr im48 wr48
  apply execute e (xs:=go2Path)
  try simp [LowZero,ne_eq] at branch
  simp only [dispatch_iff,arg2]
  simp -implicitDefEqProofs [go2Path,go2Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,link,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,readStored,n1000,n10000000,n1000000000,ip,stk,rc,target,lnk,spill,sr,im48,wr48]

end Libp2p.ShellClock.X86_64.MacOS
