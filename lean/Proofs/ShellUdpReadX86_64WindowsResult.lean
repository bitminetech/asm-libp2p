import Proofs.ShellUdpReadX86_64WindowsPrepare
namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {dest n y : Word}

def widenResult (x : Word) := Value.sext .d (x &&& 4294967295#64)

theorem resultStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 122 m v) (c : cursor s q v)
    (pointed : v.regs.r14 = dest) (val : widenResult (v.regs.rax) = y) :
    ∃ u, Single r b v (resultTrace b s) u ∧
      StateAt b s (if 2048 < y.toNat then 199 else 133) m u ∧ cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.rax = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  unfold widenResult at val
  have hi : (2048 ≤ y.toNat ∧ y ≠ 2048#64) ↔ 2048 < y.toNat := by
    rw [Ne,← BitVec.toNat_inj]
    simp only [show (2048#64).toNat = 2048 by decide]
    omega
  have ok47 : canonical (b+199#64) = true := e.targets 199 (by decide)
  apply execute (xs:=resultPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,resultPath,
    resultTrace,ip,live,stk,mem,im,
    k6,k7,k8,pointed,ct,ev,
    nv,dv,ok47,val,hi,Nat.not_lt,
    BitVec.sub_eq_iff_eq_add,Flags.subCF]
  all_goals by_cases cond : 2048 < y.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,pointed,ct,ev,nv,dv,ok47,val,hi,Nat.not_lt,BitVec.sub_eq_iff_eq_add,Flags.subCF]


def callMemory (s : Cpu) (m : Mem) (back : Word) :=
  store m (link s) back

theorem addressStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 133 m v) (c : cursor s q v)
    (pointed : v.regs.r14 = dest) (val : v.regs.rax = n) (target : canonical (addressBase b) = true) :
    ∃ u, Single r b v (addressTrace b s) u ∧
      u.rip = addressBase b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = b+158 ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r15 = n ∧
      u.mem = callMemory s m (b+158) ∧
      u.regs.rdi = desc s ∧
      u.regs.rsi = desc s+128 ∧
      u.regs.rdx = dest+24 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  simp [addressBase,BitVec.sub_eq_add_neg] at target
  apply execute (xs:=addressPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,addressPath,
    addressTrace,ip,live,stk,mem,ct,
    ev,nv,dv,pointed,val,im,
    addressBase,desc,callMemory,BitVec.sub_eq_add_neg,k6,k7,
    k8,push,link,ret,readStored,target]

theorem testStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 158 m v) (c : cursor s q v)
    (pointed : v.regs.r14 = dest) (len : v.regs.r15 = n) (val : v.regs.rax = y) :
    ∃ u, Single r b v (testTrace b s) u ∧
      StateAt b s (if y = 0#64 then 163 else 199) m u ∧ cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r15 = n := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have ok47 : canonical (b+199#64) = true := e.targets 199 (by decide)
  apply execute (xs:=testPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,testPath,
    testTrace,ip,live,stk,mem,im,
    k6,k7,k8,pointed,len,val,
    ct,ev,nv,dv,ok47]
  all_goals by_cases cond : y = 0#64 <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,pointed,len,val,ct,ev,nv,dv,ok47]

end Libp2p.ShellUdpRead.X86_64.Windows
