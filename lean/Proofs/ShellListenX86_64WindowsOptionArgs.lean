import Proofs.ShellListenX86_64WindowsBranches
namespace Libp2p.ShellListen.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}

def listenOptMem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 200) (1)
theorem listenOptMemOk1 : Stable (Workspace s) m (listenOptMem1 s q m) :=
  by unfold listenOptMem1 store; exact (reflStable (Workspace s) m).word (v:=1) (spaceSlot s 200 (by decide) (by decide))

def listenOptMem2 (s : Cpu) (q : Request) (m : Mem) := store (listenOptMem1 s q m) (frame s+word 32) (4)
theorem listenOptMemOk2 : Stable (Workspace s) m (listenOptMem2 s q m) :=
  by unfold listenOptMem2 store; exact (listenOptMemOk1 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 32 (by decide) (by decide))

def listenOptMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (listenOptMem2 s q m) (link s) (listenOptRet b)
theorem listenOptMemOk : Stable (Workspace s) m (listenOptMem b s q m) := by
  unfold listenOptMem
  have st : Stable (Workspace s) m (listenOptMem2 s q m) := listenOptMemOk2
  unfold store; exact st.word (linkInside s)

theorem listenOptStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 117 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) (dom : v.regs.r13 = family .windows q) :
    ∃ u, Single r b v (listenOptTrace b s) u ∧
      u.rip = listenOptPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = listenOptRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧ u.regs.r13 = family .windows q ∧
      u.mem = listenOptMem b s q m ∧
      u.regs.rcx = fd ∧
      u.regs.rdx = 65535 ∧
      u.regs.r8 = 4294967291 ∧
      u.regs.r9 = frame s+200 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (widen (listenOptMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  have w32 := (e.scratch 32 (by decide)).2
  have sl2 := thenWrite safe (widen (listenOptMemOk2 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im2 := loaded e sl2
  simp [word,BitVec.add_assoc,store,listenOptMem1,listenOptMem2] at im1 w200 im2 w32
  have target := e.listenOptTarget
  simp [listenOptPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=listenOptPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,listenOptPath,
    listenOptTrace,listenOptMem,ip,live,stk,mem,
    im,listenOptRet,listenOptPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,dom,k6,
    k7,k8,listenOptMem1,listenOptMem2,im1,w200,
    im2,w32,target,link,ret,readStored,
    push]

def v6Mem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 200) (1)
theorem v6MemOk1 : Stable (Workspace s) m (v6Mem1 s q m) :=
  by unfold v6Mem1 store; exact (reflStable (Workspace s) m).word (v:=1) (spaceSlot s 200 (by decide) (by decide))

def v6Mem2 (s : Cpu) (q : Request) (m : Mem) := store (v6Mem1 s q m) (frame s+word 32) (4)
theorem v6MemOk2 : Stable (Workspace s) m (v6Mem2 s q m) :=
  by unfold v6Mem2 store; exact (v6MemOk1 (s:=s) (q:=q) (m:=m)).word (v:=4) (spaceSlot s 32 (by decide) (by decide))

def v6Mem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (v6Mem2 s q m) (link s) (v6Ret b)
theorem v6MemOk : Stable (Workspace s) m (v6Mem b s q m) := by
  unfold v6Mem
  have st : Stable (Workspace s) m (v6Mem2 s q m) := v6MemOk2
  unfold store; exact st.word (linkInside s)

theorem v6Step (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 171 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (v6Trace b s) u ∧
      u.rip = v6PC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = v6Ret b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = v6Mem b s q m ∧
      u.regs.rcx = fd ∧
      u.regs.rdx = 41 ∧
      u.regs.r8 = 27 ∧
      u.regs.r9 = frame s+200 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (widen (v6MemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  have w32 := (e.scratch 32 (by decide)).2
  have sl2 := thenWrite safe (widen (v6MemOk2 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im2 := loaded e sl2
  simp [word,BitVec.add_assoc,store,v6Mem1,v6Mem2] at im1 w200 im2 w32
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
    k8,v6Mem1,v6Mem2,im1,w200,im2,
    w32,target,link,ret,readStored,push]

end Libp2p.ShellListen.X86_64.Windows
