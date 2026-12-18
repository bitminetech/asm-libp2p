import Proofs.ShellBindX86_64MacOSBranches
namespace Libp2p.ShellBind.X86_64.MacOS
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
    (h : StateAt b s 145 m v) (c : cursor s q v)
    (dom : v.regs.r13 = family .macos q) (value : m.readSize .q (frame s+48) = fd) :
    ∃ u, Single r b v (openedTrace b s) u ∧
      StateAt b s (if 2^63 ≤ fd.toNat then 430 else 159) m u ∧ cursor s q u ∧ u.regs.r13 = family .macos q ∧ u.regs.rax = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have rd := ((e.scratch 48 (by decide)).1)
  simp [word,BitVec.ofNat_eq_ofNat] at rd value
  have ok86 : canonical (b+430#64) = true := e.targets 430 (by decide)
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
    ev,nv,ok86,sign,rd]
  all_goals by_cases cond : 2^63 ≤ fd.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,dom,value,ct,ev,nv,ok86,sign,rd]
theorem openFailedStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 430 m v) (c : cursor s q v) (value : v.regs.rax = fd) :
    ∃ u, Single r b v (openFailedTrace b s) u ∧
      StateAt b s 454 m u ∧ cursor s q u ∧ u.regs.r15 = -fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok93 : canonical (b+454#64) = true := e.targets 454 (by decide)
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
    nv,ok93]

def failed (retVal : Word) := retVal &&& 4294967295#64 ≠ 0

theorem bindSocketTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 342 m v) (c : cursor s q v) (token : v.regs.r14 = fd) (value : v.regs.rax = retVal) :
    ∃ u, Single r b v (bindSocketTestTrace b s) u ∧
      StateAt b s (if retVal &&& 4294967295#64 ≠ 0 then 438 else 346) m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.rax = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok89 : canonical (b+438#64) = true := e.targets 438 (by decide)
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
    ev,nv,ok89,BitVec.and_assoc,BitVec.and_self]
  all_goals by_cases cond : retVal &&& 4294967295#64 = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,token,value,ct,ev,nv,ok89,BitVec.and_assoc,BitVec.and_self]
theorem localNameTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 379 m v) (c : cursor s q v) (token : v.regs.r14 = fd) (value : v.regs.rax = retVal) :
    ∃ u, Single r b v (localNameTestTrace b s) u ∧
      StateAt b s (if retVal &&& 4294967295#64 ≠ 0 then 438 else 383) m u ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.rax = retVal := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok89 : canonical (b+438#64) = true := e.targets 438 (by decide)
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
    ev,nv,ok89,BitVec.and_assoc,BitVec.and_self]
  all_goals by_cases cond : retVal &&& 4294967295#64 = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,token,value,ct,ev,nv,ok89,BitVec.and_assoc,BitVec.and_self]

end Libp2p.ShellBind.X86_64.MacOS
