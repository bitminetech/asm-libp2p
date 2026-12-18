import Proofs.ShellFlushX86_64MacOSSend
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


variable {nSent d x y : Word}

theorem checkStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 89 m v) (c : cursor s nSent d x v) (out : v.regs.rax = y) :
    ∃ u, Single r b v (checkTrace b s) u ∧
      StateAt b s (if y = 18446744073709551615#64 then 95 else 105) m u ∧ cursor s nSent d x u ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok31 : canonical (b+105#64) = true := e.targets 105 (by decide)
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
    err,ok31,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709551615#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,out,ct,ev,nv,dv,err,ok31,BitVec.sub_eq_iff_eq_add]
theorem negativeStep
    (e : Boundary r τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 100 m v) (c : cursor s nSent d x v)
    (ptr : v.regs.rax = τ) (errWord : m.readSize .d τ = y) (small : y.toNat < 2^32) :
    ∃ u, Single r b v (negativeTrace b τ) u ∧
      StateAt b s 105 m u ∧ cursor s nSent d x u ∧ u.regs.rax = -y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have read := e.errnoRead

  have mask : y &&& 4294967295#64 = y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod y.toNat 32).trans (Nat.mod_eq_of_lt small)
  apply execute (xs:=negativePath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,negativePath,negativeTrace,ip,
    live,stk,mem,im,k6,k7,
    k8,ptr,ct,ev,nv,dv,
    err,read,errWord,mask]

end Libp2p.ShellFlush.X86_64.MacOS
