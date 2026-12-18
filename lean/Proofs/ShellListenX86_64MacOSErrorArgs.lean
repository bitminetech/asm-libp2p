import Proofs.ShellListenX86_64MacOSBranches
namespace Libp2p.ShellListen.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def lastErrorMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (lastErrorRet b)
theorem lastErrorMemOk : Stable (Workspace s) m (lastErrorMem b s q m) := by
  unfold lastErrorMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem lastErrorStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 401 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (lastErrorTrace b s) u ∧
      u.rip = lastErrorPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = lastErrorRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = lastErrorMem b s q m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.lastErrorTarget
  simp [lastErrorPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=lastErrorPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,lastErrorPath,
    lastErrorTrace,lastErrorMem,ip,live,stk,mem,
    im,lastErrorRet,lastErrorPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,target,link,ret,readStored,push]

def closeSocketMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (closeSocketRet b)
theorem closeSocketMemOk : Stable (Workspace s) m (closeSocketMem b s q m) := by
  unfold closeSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem closeSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 406 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) (ptr : v.regs.rax = q.errnoCell)
    (rd : r.read q.errnoCell 4) :
    ∃ u, Single r b v (closeSocketTrace b s q.errnoCell) u ∧
      u.rip = closeSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = closeSocketRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.r15 = m.readSize .d q.errnoCell &&& 4294967295#64 ∧
      u.mem = closeSocketMem b s q m ∧
      u.regs.rdi = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.closeSocketTarget
  simp [closeSocketPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=closeSocketPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,closeSocketPath,
    closeSocketTrace,closeSocketMem,ip,live,stk,mem,
    im,closeSocketRet,closeSocketPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,ptr,k6,
    k7,k8,rd,target,link,ret,
    readStored,push]

end Libp2p.ShellListen.X86_64.MacOS
