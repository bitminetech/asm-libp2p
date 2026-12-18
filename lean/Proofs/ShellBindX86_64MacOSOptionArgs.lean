import Proofs.ShellBindX86_64MacOSBranches
namespace Libp2p.ShellBind.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def v6Mem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 200) (1)
theorem v6MemOk1 : Stable (Workspace s) m (v6Mem1 s q m) :=
  by unfold v6Mem1 store; exact (reflStable (Workspace s) m).word (v:=1) (spaceSlot s 200 (by decide) (by decide))

def v6Mem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (v6Mem1 s q m) (link s) (v6Ret b)
theorem v6MemOk : Stable (Workspace s) m (v6Mem b s q m) := by
  unfold v6Mem
  have st : Stable (Workspace s) m (v6Mem1 s q m) := v6MemOk1
  unfold store; exact st.word (linkInside s)

theorem v6Step (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 168 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (v6Trace b s) u ∧
      u.rip = v6PC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = v6Ret b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = v6Mem b s q m ∧
      u.regs.rdi = fd ∧
      u.regs.rsi = 41 ∧
      u.regs.rdx = 27 ∧
      u.regs.rcx = frame s+200 ∧
      u.regs.r8 = 4 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (widen (v6MemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,v6Mem1] at im1 w200
  have target := e.v6Target
  simp [v6PC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=v6Path) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,v6Path,
    v6Trace,v6Mem,ip,live,stk,mem,
    im,v6Ret,v6PC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,v6Mem1,im1,w200,target,link,
    ret,readStored,push]

def recvBufMem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 200) (4194304)
theorem recvBufMemOk1 : Stable (Workspace s) m (recvBufMem1 s q m) :=
  by unfold recvBufMem1 store; exact (reflStable (Workspace s) m).word (v:=4194304) (spaceSlot s 200 (by decide) (by decide))

def recvBufMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (recvBufMem1 s q m) (link s) (recvBufRet b)
theorem recvBufMemOk : Stable (Workspace s) m (recvBufMem b s q m) := by
  unfold recvBufMem
  have st : Stable (Workspace s) m (recvBufMem1 s q m) := recvBufMemOk1
  unfold store; exact st.word (linkInside s)

theorem recvBufStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 212 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (recvBufTrace b s) u ∧
      u.rip = recvBufPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = recvBufRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = recvBufMem b s q m ∧
      u.regs.rdi = fd ∧
      u.regs.rsi = 65535 ∧
      u.regs.rdx = 4098 ∧
      u.regs.rcx = frame s+200 ∧
      u.regs.r8 = 4 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (widen (recvBufMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,recvBufMem1] at im1 w200
  have target := e.recvBufTarget
  simp [recvBufPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=recvBufPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,recvBufPath,
    recvBufTrace,recvBufMem,ip,live,stk,mem,
    im,recvBufRet,recvBufPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,recvBufMem1,im1,w200,target,link,
    ret,readStored,push]

def sendBufMem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 200) (4194304)
theorem sendBufMemOk1 : Stable (Workspace s) m (sendBufMem1 s q m) :=
  by unfold sendBufMem1 store; exact (reflStable (Workspace s) m).word (v:=4194304) (spaceSlot s 200 (by decide) (by decide))

def sendBufMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (sendBufMem1 s q m) (link s) (sendBufRet b)
theorem sendBufMemOk : Stable (Workspace s) m (sendBufMem b s q m) := by
  unfold sendBufMem
  have st : Stable (Workspace s) m (sendBufMem1 s q m) := sendBufMemOk1
  unfold store; exact st.word (linkInside s)

theorem sendBufStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 256 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (sendBufTrace b s) u ∧
      u.rip = sendBufPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = sendBufRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = sendBufMem b s q m ∧
      u.regs.rdi = fd ∧
      u.regs.rsi = 65535 ∧
      u.regs.rdx = 4097 ∧
      u.regs.rcx = frame s+200 ∧
      u.regs.r8 = 4 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (widen (sendBufMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,sendBufMem1] at im1 w200
  have target := e.sendBufTarget
  simp [sendBufPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=sendBufPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,sendBufPath,
    sendBufTrace,sendBufMem,ip,live,stk,mem,
    im,sendBufRet,sendBufPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,sendBufMem1,im1,w200,target,link,
    ret,readStored,push]

end Libp2p.ShellBind.X86_64.MacOS
