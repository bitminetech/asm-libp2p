import Proofs.ShellFlushX86_64WindowsSend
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


variable {nSent d x y : Word}

theorem widenCount (v : Word) :
    Value.sext .d (v &&& 4294967295#64) = signed32 v := by
  simp [Value.sext,Value.trunc,Value.msb,Size.signBit,Size.bits,Size.mask,signed32,
    BitVec.and_assoc]
theorem checkStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 87 m v) (c : cursor s nSent d x v) (out : signed32 (v.regs.rax) = y) :
    ∃ u, Single r b v (checkTrace b s) u ∧
      StateAt b s (if y = 18446744073709551615#64 then 96 else 106) m u ∧ cursor s nSent d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok32 : canonical (b+106#64) = true := e.targets 106 (by decide)
  apply execute (xs:=checkPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,checkPath,checkTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,out,ct,ev,nv,dv,
    err,ok32,widenCount,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709551615#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,out,ct,ev,nv,dv,err,ok32,widenCount,BitVec.sub_eq_iff_eq_add]
theorem negativeStep
    (e : Boundary r b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 101 m v) (c : cursor s nSent d x v)
    (errWord : (v.regs.rax &&& 4294967295#64) = y) :
    ∃ u, Single r b v (negativeTrace b s) u ∧
      StateAt b s 106 m u ∧ cursor s nSent d x u ∧ u.regs.rax = -y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have mask : y &&& 4294967295#64 = y := by
    rw [← errWord]
    simp [BitVec.and_assoc]
  apply execute (xs:=negativePath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,negativePath,negativeTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,errWord,ct,ev,nv,dv,
    err,mask]

end Libp2p.ShellFlush.X86_64.Windows
