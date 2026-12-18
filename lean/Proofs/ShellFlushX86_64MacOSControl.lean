import Proofs.ShellFlushX86_64MacOSStart
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}

variable {n d x y : Word}

theorem compactStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 126 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (compactTrace b s) u ∧
      StateAt b s (if n = 0#64 then 276 else 135) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok75 : canonical (b+276#64) = true := e.targets 276 (by decide)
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
    ok75,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,dv,err,ok75,BitVec.sub_eq_iff_eq_add]

theorem normalStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 234 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (normalTrace b s) u ∧
      StateAt b s (if x = 0#64 then 276 else 239) m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok75 : canonical (b+276#64) = true := e.targets 276 (by decide)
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
    ok75,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : x = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ct,ev,nv,dv,err,ok75,BitVec.sub_eq_iff_eq_add]

theorem skipStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 239 m v) (c : cursor s n d x v) :
    ∃ u, Single r b v (skipTrace b s) u ∧
      StateAt b s 252 m u ∧ cursor s n d x u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok69 : canonical (b+252#64) = true := e.targets 252 (by decide)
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
    ok69,BitVec.sub_eq_iff_eq_add]

theorem failedStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 241 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (failedTrace b s) u ∧
      StateAt b s (if n = 0#64 then 252 else 194) m u ∧ cursor s n d (-y) u := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok53 : canonical (b+194#64) = true := e.targets 194 (by decide)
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
    err,ok53,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : n = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok53,BitVec.sub_eq_iff_eq_add]

theorem replyStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 105 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (replyTrace b s) u ∧
      StateAt b s (if y = 18446744073709551581#64 then 126 else 111) m u ∧ cursor s n d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok39 : canonical (b+126#64) = true := e.targets 126 (by decide)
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
    err,ok39,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709551581#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok39,BitVec.sub_eq_iff_eq_add]

theorem zeroStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 111 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (zeroTrace b s) u ∧
      StateAt b s (if y = 0#64 then 126 else 116) m u ∧ cursor s n d x u ∧ u.regs.rax = y ∧ Cc.eval .s u.flags = Value.msb .q y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok39 : canonical (b+126#64) = true := e.targets 126 (by decide)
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
    err,ok39,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok39,BitVec.sub_eq_iff_eq_add]

theorem testStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 116 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) (sign : Cc.eval .s v.flags = Value.msb .q y) :
    ∃ u, Single r b v (testTrace b s) u ∧
      StateAt b s (if Value.msb .q y = true then 241 else 118) m u ∧ cursor s n d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok65 : canonical (b+241#64) = true := e.targets 241 (by decide)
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
    err,ok65,BitVec.sub_eq_iff_eq_add,sign]
  all_goals by_cases cond : Value.msb .q y = true <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,rc,ct,ev,nv,dv,err,ok65,BitVec.sub_eq_iff_eq_add,sign]

theorem creditStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 118 m v) (c : cursor s n d x v) (rc : v.regs.rax = y) :
    ∃ u, Single r b v (creditTrace b s) u ∧
      StateAt b s (if n+y = d then 126 else 65) m u ∧ cursor s (n+y) d x u := by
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

end Libp2p.ShellFlush.X86_64.MacOS
