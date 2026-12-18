import Proofs.ShellListenX86_64WindowsWorkspace
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

theorem resultPtrStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 23 m v)
    (ct : v.regs.rbx = context s)
    (ev : v.regs.rbp = input s)
    (arg : v.regs.rdx = result s) :
    ∃ u, Single r b v (resultPtrTrace b s) u ∧
      StateAt b s 26 m u ∧ cursor s q u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=resultPtrPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,resultPtrPath,
    resultPtrTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,arg]
theorem okStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 389 m v) :
    ∃ u, Single r b v (okTrace b s) u ∧
      StateAt b s 391 m u ∧ u.regs.rax = 0 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=okPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,okPath,
    okTrace,ip,live,stk,mem,im,
    k6,k7,k8]
theorem capacityStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 52 m v) (c : cursor s q v)
    (count : m.readSize .q (context s+32) = word q.count) :
    ∃ u, Single r b v (capacityTrace b s) u ∧
      StateAt b s (if 4 ≤ q.count then 385 else 69) m u ∧ cursor s q u ∧ u.regs.r15 = invalid .windows := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have rd := (e.counters.1)
  have nat : (word q.count).toNat = q.count := by
    have := e.valid.bound
    simp [word];omega
  simp [word] at count nat rd
  have modEq := Nat.mod_eq_of_lt nat
  have ok85 : canonical (b+385#64) = true := e.targets 385 (by decide)
  apply execute (xs:=capacityPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,capacityPath,
    capacityTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    ok85,count,rd,modEq,invalid,Flags.subCF,
    Nat.not_le]
  all_goals by_cases cond : 4 ≤ q.count <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,ok85,count,rd,modEq,invalid,Flags.subCF,Nat.not_le]
theorem familyTestStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 69 m v) (c : cursor s q v) :
    ∃ u, Single r b v (familyTestTrace b s) u ∧
      StateAt b s (if q.address.family = 6 then 81 else 86) m u ∧ cursor s q u ∧ u.regs.rdi = 2 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have rd := (e.readFamily)
  have val : m.readSize .q (input s) = q.address.family := by
    refine Eq.trans (fixed safe ?_) e.familyRead
    intro x hit own
    apply e.inputFree _ own
    exact slice (p:=input s) (k:=0) (by decide : 0+8 ≤ 32)
      (by simpa [word] using hit)
  have ok23 : canonical (b+86#64) = true := e.targets 86 (by decide)
  apply execute (xs:=familyTestPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,familyTestPath,
    familyTestTrace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv,
    ok23,val,rd]
  all_goals rcases e.valid.family with f|f <;> simp [f,Cpu.setRipChecked,Cpu.setRip,Flags.subCF,ok23]
  all_goals exact k8
theorem ipv6Step
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 81 m v) (c : cursor s q v) :
    ∃ u, Single r b v (ipv6Trace b s) u ∧
      StateAt b s 86 m u ∧ cursor s q u ∧ u.regs.rdi = 23 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=ipv6Path) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,ipv6Path,
    ipv6Trace,ip,live,stk,mem,im,
    k6,k7,k8,ct,ev,nv]

end Libp2p.ShellListen.X86_64.Windows
