import Proofs.ShellCloseX86_64WindowsScan
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem counter (n : Nat) (h : n+1 ≤ 65536) :
    word (n+1) - 1 = word n ∧ (word n = 0 ↔ n = 0) := by
  constructor
  · simp [word,BitVec.ofNat_add,BitVec.add_sub_cancel]
  · constructor
    · intro eq
      have hz := congrArg BitVec.toNat eq
      simp [word] at hz
      omega
    · rintro rfl
      rfl

theorem checkStep {p d : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 79 m v) (cur : cursor n p d v)
    (fd : Word) (desc : v.regs.rdi = fd) :
    ∃ u, Single r b v (checkTrace b s) u ∧
      StateAt b s (if fd = noneSocket then 123 else 85) m u ∧
      cursor n p d u ∧ u.regs.rdi = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have ok28 : canonical (b+123#64) = true := e.targets 123 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=checkPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,checkPath,checkTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,ok28,desc,
    BitVec.sub_eq_iff_eq_add]
  all_goals by_cases choice : fd = 18446744073709551615#64 <;> simp [choice,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,stk,ptr,num,inc,k0,k1,k2,k3,k4,k5,k6,k7,k8,desc,ok28]

theorem tickStep {p d : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 123 m v) (cur : cursor (n+1) p d v)
    (bound : n+1 ≤ 65536)  :
    ∃ u, Single r b v (tickTrace b s) u ∧
      StateAt b s (if n = 0 then 129 else 36) m u ∧
      cursor n p d u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have ok7 : canonical (b+36#64) = true := e.targets 36 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  obtain ⟨dec,eq⟩ := counter n bound
  simp [word,BitVec.ofNat_add] at dec eq num
  apply execute (xs:=tickPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,tickPath,tickTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,ok7,dec,
    eq,BitVec.ofNat_add]
  all_goals by_cases choice : n = 0 <;> simp [choice,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,stk,ptr,num,inc,k0,k1,k2,k3,k4,k5,k6,k7,k8,ok7]

end Libp2p.ShellClose.X86_64.Windows
