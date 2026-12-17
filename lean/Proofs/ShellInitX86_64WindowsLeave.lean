import Proofs.ShellInitX86_64WindowsBranch
namespace Libp2p.ShellInit.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}
open ShellLayout (Params valid rounded stride pollOffset entriesOffset)

theorem leave {st : Word} (e : Boundary r b s) (h : Exit b s m st v)
    (safe : Stable (owned s) s.mem m) :
    ∃ u, Single r b v (leaveTrace b s) u ∧ Preserved s u ∧ u.regs.rax = st ∧ u.mem = m := by
  obtain ⟨⟨ip,live,stk,held,mem⟩,rc⟩ := h
  have im := loaded e safe
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  have back := retStable e safe
  have can := e.canonicalRet
  unfold ret at can back
  simp [frame,BitVec.sub_eq_add_neg] at stk
  apply execute (xs:=leavePath) e
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,entryAt,noneSocket,leavePath,leaveTrace,
    ip,live,stk,mem,im,rc,
    Preserved,frame,BitVec.sub_eq_add_neg,ret,back,can,
    e.retR,k0,k1,k2,k3,k4,
    k5,k6,k7,k8]

end Libp2p.ShellInit.X86_64.Windows
