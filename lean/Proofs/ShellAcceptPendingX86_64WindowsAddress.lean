import Proofs.ShellAcceptPendingX86_64WindowsWrites
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {dest slot fd : Word}

def callMemory (s : Cpu) (m : Mem) (back : Word) :=
  store m (link s) back

theorem addressStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 225 m v) (c : cursor s q v)
    (pointed : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) (val : v.regs.r15 = fd) (target : canonical (addressBase b) = true) :
    ∃ u, Single r b v (addressTrace b s) u ∧
      u.rip = addressBase b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = b+247 ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧ u.regs.r15 = fd ∧
      u.mem = callMemory s m (b+247) ∧
      u.regs.rdi = desc s ∧
      u.regs.rsi = desc s+128 ∧
      u.regs.rdx = dest+24 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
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
    ev,nv,atSlot,pointed,val,im,
    addressBase,desc,callMemory,BitVec.sub_eq_add_neg,k6,k7,
    k8,push,link,ret,readStored,target]

end Libp2p.ShellAcceptPending.X86_64.Windows
