import Proofs.ShellListenX86_64LinuxBranches
namespace Libp2p.ShellListen.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {fd retVal : Word}

theorem sign (x : Word) : Value.msb .q x = decide (2^63 ≤ x.toNat) := by
  change x.msb = _
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  omega
theorem openedStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 103 m v) (c : cursor s q v)
    (dom : v.regs.r13 = family .linux q) (value : v.regs.rax = fd) :
    ∃ u, Single r b v (openedTrace b s) u ∧
      StateAt b s (if 2^63 ≤ fd.toNat then 364 else 112) m u ∧ cursor s q u ∧ u.regs.r13 = family .linux q ∧ u.regs.rax = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok77 : canonical (b+364#64) = true := e.targets 364 (by decide)
  apply execute (xs:=openedPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,openedPath,
    openedTrace,ip,live,stk,mem,im,
    k6,k7,k8,dom,value,ct,
    ev,nv,ok77,sign]
  all_goals by_cases cond : 2^63 ≤ fd.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,dom,value,ct,ev,nv,ok77,sign]
theorem openFailedStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 364 m v) (c : cursor s q v) (value : v.regs.rax = fd) :
    ∃ u, Single r b v (openFailedTrace b s) u ∧
      StateAt b s 388 m u ∧ cursor s q u ∧ u.regs.r15 = -fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok84 : canonical (b+388#64) = true := e.targets 388 (by decide)
  apply execute (xs:=openFailedPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,openFailedPath,
    openFailedTrace,ip,live,stk,mem,im,
    k6,k7,k8,value,ct,ev,
    nv,ok84]

def failed (retVal : Word) := 2^63 ≤ retVal.toNat

theorem bindSocketTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 257 m v) (c : cursor s q v) (token : v.regs.r14 = fd) (value : v.regs.rax = retVal) :
    ∃ u, Single r b v (bindSocketTestTrace b s) u ∧
      StateAt b s (if 2^63 ≤ retVal.toNat then 372 else 262) m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.rax = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok80 : canonical (b+372#64) = true := e.targets 372 (by decide)
  apply execute (xs:=bindSocketTestPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,bindSocketTestPath,
    bindSocketTestTrace,ip,live,stk,mem,im,
    k6,k7,k8,token,value,ct,
    ev,nv,ok80,sign]
  all_goals by_cases cond : 2^63 ≤ retVal.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,token,value,ct,ev,nv,ok80,sign]
theorem listenSocketTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 277 m v) (c : cursor s q v) (token : v.regs.r14 = fd) (value : v.regs.rax = retVal) :
    ∃ u, Single r b v (listenSocketTestTrace b s) u ∧
      StateAt b s (if 2^63 ≤ retVal.toNat then 372 else 282) m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.rax = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok80 : canonical (b+372#64) = true := e.targets 372 (by decide)
  apply execute (xs:=listenSocketTestPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,listenSocketTestPath,
    listenSocketTestTrace,ip,live,stk,mem,im,
    k6,k7,k8,token,value,ct,
    ev,nv,ok80,sign]
  all_goals by_cases cond : 2^63 ≤ retVal.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,token,value,ct,ev,nv,ok80,sign]
theorem localNameTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 317 m v) (c : cursor s q v) (token : v.regs.r14 = fd) (value : v.regs.rax = retVal) :
    ∃ u, Single r b v (localNameTestTrace b s) u ∧
      StateAt b s (if 2^63 ≤ retVal.toNat then 372 else 322) m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.rax = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok80 : canonical (b+372#64) = true := e.targets 372 (by decide)
  apply execute (xs:=localNameTestPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,localNameTestPath,
    localNameTestTrace,ip,live,stk,mem,im,
    k6,k7,k8,token,value,ct,
    ev,nv,ok80,sign]
  all_goals by_cases cond : 2^63 ≤ retVal.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,token,value,ct,ev,nv,ok80,sign]

end Libp2p.ShellListen.X86_64.Linux
