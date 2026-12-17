import Proofs.ShellClockX86_64LinuxGo0
namespace Libp2p.ShellClock.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem} {q : Samples}


theorem err0 (e : Boundary r b s) (h : Back b s 0 v)
    (rc : v.regs.rax = q.first) (branch : ¬(q.first = 0)) :
    ∃ t, Single r b v (err0Trace b s) t ∧
      (Preserved s t ∧ t.regs.rax = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have rr := retStable e safe.st
  have rx := e.canonicalRet
  have r0 := e.retR
  have at34 := e.targets 121 (by decide)
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret] at ip stk ptr rc rr rx r0 at34
  apply execute e (xs:=err0Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,err0Path,err0Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,ip,stk,ptr,rc,rr,rx,r0,at34]


theorem err1 (e : Boundary r b s) (h : Back b s 1 v)
    (rc : v.regs.rax = q.second) (branch : ¬(q.second = 0)) :
    ∃ t, Single r b v (err1Trace b s) t ∧
      (Preserved s t ∧ t.regs.rax = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have rr := retStable e safe.st
  have rx := e.canonicalRet
  have r0 := e.retR
  have at34 := e.targets 121 (by decide)
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret] at ip stk ptr rc rr rx r0 at34
  apply execute e (xs:=err1Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,err1Path,err1Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,ip,stk,ptr,rc,rr,rx,r0,at34]


theorem err2 (e : Boundary r b s) (h : Back b s 2 v)
    (rc : v.regs.rax = q.entropy) (branch : ¬(q.entropy = 32)) :
    ∃ t, Single r b v (err2Trace b s) t ∧
      (Preserved s t ∧ t.regs.rax = 8 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have rr := retStable e safe.st
  have rx := e.canonicalRet
  have r0 := e.retR
  have at34 := e.targets 121 (by decide)
  have diff : (q.entropy + 18446744073709551584#64 = 0#64) ↔ q.entropy = 32#64 := by
    have hh := BitVec.add_left_inj (x:=q.entropy) (y:=32#64) (18446744073709551584#64)
    simpa using hh
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret] at ip stk ptr rc rr rx r0 at34
  apply execute e (xs:=err2Path)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,err2Path,err2Trace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,diff,ip,stk,ptr,rc,rr,rx,r0,at34]


theorem ok (e : Boundary r b s) (h : Back b s 2 v)
    (rc : v.regs.rax = q.entropy) (branch : q.entropy = 32) :
    ∃ t, Single r b v (okTrace b s) t ∧
      (Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = v.mem) := by
  obtain ⟨ip,alive,held,stk,safe,ptr⟩ := h
  have im := loaded e safe.st
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  try simp [LowZero,ne_eq] at branch
  have rr := retStable e safe.st
  have rx := e.canonicalRet
  have r0 := e.retR
  have at34 := e.targets 121 (by decide)
  have diff : (q.entropy + 18446744073709551584#64 = 0#64) ↔ q.entropy = 32#64 := by
    have hh := BitVec.add_left_inj (x:=q.entropy) (y:=32#64) (18446744073709551584#64)
    simpa using hh
  simp -implicitDefEqProofs [entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret] at ip stk ptr rc rr rx r0 at34
  apply execute e (xs:=okPath)
  try simp [LowZero,ne_eq] at branch
  simp -implicitDefEqProofs [Preserved,okPath,okTrace,Located,trace,roll,effect,Kept,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,
      Value.isZero,Cpu.undefBit,Value.writeView,Cpu.setMdPair,divStep,mulStep,
      LowZero,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,Flags.subResult,qtrunc,low,masked,zero32,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,entry,frame,origin,resume,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,initial,monotonic,darwinUs,darwinUnix,windowsUnix,ret,(show Value.trunc .d 32#64 = 32#64 by decide),(show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 2#64 = 2#64 by decide),(show Value.trunc .d 6#64 = 6#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),(show Value.trunc .d 228#64 = 228#64 by decide),(show Value.trunc .d 318#64 = 318#64 by decide),(show Value.trunc .d 1000#64 = 1000#64 by decide),(show Value.trunc .d 1000000#64 = 1000000#64 by decide),(show Value.trunc .d 10000000#64 = 10000000#64 by decide),(show Value.trunc .d 1000000000#64 = 1000000000#64 by decide),
    alive,im,k0,k1,k2,k3,k4,k5,k6,k7,k8,branch,diff,ip,stk,ptr,rc,rr,rx,r0,at34]

end Libp2p.ShellClock.X86_64.Linux
