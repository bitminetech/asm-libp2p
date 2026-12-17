import Proofs.ShellCloseX86_64WindowsControl
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


def Header (s : Cpu) (m : Mem) :=
  m.readSize .q (context s+8) = word (capacity s) ∧ m.readSize .q (context s+24) = stride s ∧
  m.readSize .q (context s+88) = entries s

theorem switchStep {old : Mem} (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 129 m v)
    (inc : v.regs.rdx = 0) (header : Header s m) :
    ∃ u, Single r b v (switchTrace b s) u ∧
      StateAt b s 36 m u ∧
      cursor (capacity s) (context s+entries s) (stride s) u := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e h.stable
  have ctx := h.save
  have rd := (e.scratch 32 (by decide)).1
  simp [word] at rd
  unfold saved at ctx
  have ok7 : canonical (b+36#64) = true := e.targets 36 (by decide)
  obtain ⟨cap,step,ofs⟩ := header
  have r8 := (e.read 8 (by have := e.header;omega))
  simp [word] at r8
  have r24 := (e.read 24 (by have := e.header;omega))
  simp [word] at r24
  have r88 := (e.read 88 (by have := e.header;omega))
  simp [word] at r88
  simp [word] at ctx cap step ofs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=switchPath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,switchPath,switchTrace,ip,
    live,stk,mem,ctx,rd,inc,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,ok7,r8,
    r24,r88,cap,step,ofs,cursor]
  all_goals simp [word,BitVec.add_comm,cap]

theorem doneStep {old : Mem} (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 129 m v)
    (inc : v.regs.rdx = stride s)  :
    ∃ u, Single r b v (doneTrace b s) u ∧
      StateAt b s 157 m u ∧
      u.regs.rdi = context s := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  have im := loaded e h.stable
  have ctx := h.save
  have rd := (e.scratch 32 (by decide)).1
  simp [word] at rd
  unfold saved at ctx
  have ok38 : canonical (b+157#64) = true := e.targets 157 (by decide)
  have ne : stride s ≠ 0#64 := by intro eq; have := e.step.1; simp [eq] at this
  simp [word] at ctx
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  apply execute (xs:=donePath) e
  simp only [StateAt]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,donePath,doneTrace,ip,
    live,stk,mem,ctx,rd,inc,
    im,k0,k1,k2,k3,k4,
    k5,k6,k7,k8,ok38,ne]

end Libp2p.ShellClose.X86_64.Windows
