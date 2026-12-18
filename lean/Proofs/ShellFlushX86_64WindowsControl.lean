import Proofs.ShellFlushX86_64WindowsStart
namespace Libp2p.ShellFlush.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

variable {n d x y : Word}

theorem compactStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 129 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (compactTrace b s) u ∧
      StateAt b s (if n = 0#64 then 279 else 138) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok76 : canonical (b+279#64) = true := e.targets 279 (by decide)
  apply execute (xs:=compactPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,compactPath,compactTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,nv,dv,err,
    ok76,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,dv,err,ok76,BitVec.sub_eq_iff_eq_add]

theorem normalStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 237 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (normalTrace b s) u ∧
      StateAt b s (if x = 0#64 then 279 else 242) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok76 : canonical (b+279#64) = true := e.targets 279 (by decide)
  apply execute (xs:=normalPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,normalPath,normalTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,nv,dv,err,
    ok76,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : x = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,dv,err,ok76,BitVec.sub_eq_iff_eq_add]

theorem skipStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 242 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (skipTrace b s) u ∧
      StateAt b s 255 m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok70 : canonical (b+255#64) = true := e.targets 255 (by decide)
  apply execute (xs:=skipPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,skipPath,skipTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ct,ev,nv,dv,err,
    ok70,BitVec.sub_eq_iff_eq_add]

theorem failedStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 244 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (failedTrace b s) u ∧
      StateAt b s (if n = 0#64 then 255 else 197) m u ∧ cursor s n d (-y) u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok54 : canonical (b+197#64) = true := e.targets 197 (by decide)
  apply execute (xs:=failedPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,failedPath,failedTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,rc,ct,ev,nv,dv,
    err,ok54,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok54,BitVec.sub_eq_iff_eq_add]

theorem replyStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 106 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (replyTrace b s) u ∧
      StateAt b s (if y = 18446744073709541581#64 then 129 else 114) m u ∧ cursor s n d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok40 : canonical (b+129#64) = true := e.targets 129 (by decide)
  apply execute (xs:=replyPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,replyPath,replyTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,rc,ct,ev,nv,dv,
    err,ok40,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709541581#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok40,BitVec.sub_eq_iff_eq_add]

theorem zeroStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 114 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (zeroTrace b s) u ∧
      StateAt b s (if y = 0#64 then 129 else 119) m u ∧ cursor s n d x u ∧ u.regs.rax = y ∧ Cc.eval .s u.flags = Value.msb .q y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok40 : canonical (b+129#64) = true := e.targets 129 (by decide)
  apply execute (xs:=zeroPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,zeroPath,zeroTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,rc,ct,ev,nv,dv,
    err,ok40,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok40,BitVec.sub_eq_iff_eq_add]

theorem testStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 119 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) (sign : Cc.eval .s v.flags = Value.msb .q y) :
    ∃ u, Single r b v (testTrace b s) u ∧
      StateAt b s (if Value.msb .q y = true then 244 else 121) m u ∧ cursor s n d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok66 : canonical (b+244#64) = true := e.targets 244 (by decide)
  simp [Cc.eval] at sign
  apply execute (xs:=testPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,testPath,testTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,rc,ct,ev,nv,dv,
    err,ok66,BitVec.sub_eq_iff_eq_add,sign]
  all_goals by_cases cond : Value.msb .q y = true <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok66,BitVec.sub_eq_iff_eq_add,sign]

theorem creditStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 121 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (creditTrace b s) u ∧
      StateAt b s (if n+y = d then 129 else 65) m u ∧ cursor s (n+y) d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok20 : canonical (b+65#64) = true := e.targets 65 (by decide)
  apply execute (xs:=creditPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,creditPath,creditTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,rc,ct,ev,nv,dv,
    err,ok20,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : n+y = d <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok20,BitVec.sub_eq_iff_eq_add]

end Libp2p.ShellFlush.X86_64.Windows
