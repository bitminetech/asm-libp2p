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

def openSocketMem (_b : Word) (_s : Cpu) (_q : Request) (m : Mem) := m
theorem openSocketMemOk : Stable (Workspace s) m (openSocketMem b s q m) := by
  unfold openSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem openSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 86 m v) (c : cursor s q v) (dom : v.regs.rdi = family .linux q) :
    ∃ u, Single r b v (openSocketTrace b s) u ∧
      u.rip = openSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = frame s ∧
      u.rip + 2 = openSocketRet b ∧ cursor s q u ∧ u.regs.r13 = family .linux q ∧
      u.mem = openSocketMem b s q m ∧
      u.regs.rdi = family .linux q ∧
      u.regs.rsi = 526337 ∧
      u.regs.rdx = 0 ∧
      u.regs.rax = 41 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  apply execute (xs:=openSocketPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,openSocketPath,
    openSocketTrace,openSocketMem,ip,live,stk,mem,
    im,openSocketRet,openSocketPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,dom,k6,k7,
    k8]

end Libp2p.ShellListen.X86_64.Linux
