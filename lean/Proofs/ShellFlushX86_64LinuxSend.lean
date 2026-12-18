import Models.ShellFlushX86_64LinuxNative
import Proofs.ShellFlushX86_64LinuxControl
namespace Libp2p.ShellFlush.X86_64.Linux
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def outgoing (_s : Cpu) (m : Mem) (_back : Word) :=
  m

variable {nSent d x : Word}

theorem sendStep (e : Boundary r b s q l) (localMem : Stable (stack s) s.mem m)
    (h : StateAt b s 65 m v) (c : cursor s nSent d x v) :
    ∃ u, Single r b v (sendTrace b s) u ∧
      AtCall s (api b) (resume b) nSent d x u ∧
      u.mem = outgoing s m (resume b) ∧
      u.regs.rdi = l.socket ∧
      u.regs.rsi = payload s+nSent ∧
      u.regs.rdx = d-nSent ∧
      u.regs.r10 = 16448 ∧
      u.regs.r8 = 0 ∧
      u.regs.r9 = 0 ∧
      u.regs.rax = 44 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  have safe := localOnly (q:=q) localMem
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have read := (e.read 0 (by decide))
  have sock := localRead e localMem 0 (by decide)
  simp [word,e.socket] at read sock
  apply execute (xs:=sendPath) e
  simp only [AtCall]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,sendPath,sendTrace,outgoing,
    ct,ev,nv,dv,err,ip,
    live,stk,mem,im,resume,api,
    payload,BitVec.sub_eq_add_neg,k6,k7,k8,read,
    sock]
  exact BitVec.add_comm _ _

end Libp2p.ShellFlush.X86_64.Linux
