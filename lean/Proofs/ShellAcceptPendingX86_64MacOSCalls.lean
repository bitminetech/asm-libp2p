import Proofs.ShellAcceptPendingX86_64MacOSSearch
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {dest slot : Word}

def outgoing (s : Cpu) (m : Mem) (back : Word) :=
  store m (link s) back

def acceptMem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 176) (128)
theorem acceptMemOk1 : Stable (stack s) m (acceptMem1 s q m) :=
  by unfold acceptMem1 store; exact (reflStable (stack s) m).word (v:=128) (stackSlot s 176 (by decide))

def acceptMem2 (s : Cpu) (q : Request) (m : Mem) := store (acceptMem1 s q m) (frame s+word 184) (q.listener)
theorem acceptMemOk2 : Stable (stack s) m (acceptMem2 s q m) :=
  by unfold acceptMem2 store; exact (acceptMemOk1 (s:=s) (m:=m) (q:=q)).word (v:=q.listener) (stackSlot s 184 (by decide))

def acceptMem3 (s : Cpu) (q : Request) (m : Mem) := store (acceptMem2 s q m) (frame s+word 192) (4)
theorem acceptMemOk3 : Stable (stack s) m (acceptMem3 s q m) :=
  by unfold acceptMem3 store; exact (acceptMemOk2 (s:=s) (m:=m) (q:=q)).word (v:=4) (stackSlot s 192 (by decide))

def acceptMem4 (s : Cpu) (q : Request) (m : Mem) := store (acceptMem3 s q m) (frame s+word 200) (4)
theorem acceptMemOk4 : Stable (stack s) m (acceptMem4 s q m) :=
  by unfold acceptMem4 store; exact (acceptMemOk3 (s:=s) (m:=m) (q:=q)).word (v:=4) (stackSlot s 200 (by decide))

def acceptMem5 (s : Cpu) (q : Request) (m : Mem) := store (acceptMem4 s q m) (frame s+word 208) (2)
theorem acceptMemOk5 : Stable (stack s) m (acceptMem5 s q m) :=
  by unfold acceptMem5 store; exact (acceptMemOk4 (s:=s) (m:=m) (q:=q)).word (v:=2) (stackSlot s 208 (by decide))

def acceptMem6 (s : Cpu) (q : Request) (m : Mem) := store (acceptMem5 s q m) (frame s+word 216) (1)
theorem acceptMemOk6 : Stable (stack s) m (acceptMem6 s q m) :=
  by unfold acceptMem6 store; exact (acceptMemOk5 (s:=s) (m:=m) (q:=q)).word (v:=1) (stackSlot s 216 (by decide))

def acceptMem (s : Cpu) (q : Request) (m : Mem) := acceptMem6 s q m
theorem acceptMemOk : Stable (stack s) m (acceptMem s q m) := acceptMemOk6 (q:=q)

theorem acceptStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 97 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) :
    ∃ u, Single r b v (acceptTrace b s) u ∧
      u.rip = acceptPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = acceptRet b ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧
      u.mem = outgoing s (acceptMem s q m) (acceptRet b) ∧
      u.regs.rdi = desc s+136 ∧
      u.regs.rsi = desc s ∧
      u.regs.rdx = desc s+128 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w176 := (e.scratch 176 (by decide)).2
  have sl1 := thenWrite safe (localOnly (acceptMemOk1 (s:=s) (m:=m) (q:=q)))
  have im1 := loaded e sl1
  have w184 := (e.scratch 184 (by decide)).2
  have sl2 := thenWrite safe (localOnly (acceptMemOk2 (s:=s) (m:=m) (q:=q)))
  have im2 := loaded e sl2
  have w192 := (e.scratch 192 (by decide)).2
  have sl3 := thenWrite safe (localOnly (acceptMemOk3 (s:=s) (m:=m) (q:=q)))
  have im3 := loaded e sl3
  have w200 := (e.scratch 200 (by decide)).2
  have sl4 := thenWrite safe (localOnly (acceptMemOk4 (s:=s) (m:=m) (q:=q)))
  have im4 := loaded e sl4
  have w208 := (e.scratch 208 (by decide)).2
  have sl5 := thenWrite safe (localOnly (acceptMemOk5 (s:=s) (m:=m) (q:=q)))
  have im5 := loaded e sl5
  have w216 := (e.scratch 216 (by decide)).2
  have sl6 := thenWrite safe (localOnly (acceptMemOk6 (s:=s) (m:=m) (q:=q)))
  have im6 := loaded e sl6
  simp [word,BitVec.add_assoc,store,acceptMem1,acceptMem2,acceptMem3,acceptMem4,acceptMem5,acceptMem6] at im1 w176 im2 w184 im3 w192 im4 w200 im5 w208 im6 w216
  have target := e.openTarget
  simp [acceptPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=acceptPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,acceptPath,
    acceptTrace,acceptMem,outgoing,ip,live,stk,
    mem,im,acceptRet,acceptPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,ptr,atSlot,
    k6,k7,k8,acceptMem1,acceptMem2,acceptMem3,
    acceptMem4,acceptMem5,acceptMem6,im1,w176,im2,
    w184,im3,w192,im4,w200,im5,
    w208,im6,w216,target,link,ret,
    readStored,push]

def optionMem1 (s : Cpu) (m : Mem) := store (m) (frame s+word 200) (1)
theorem optionMemOk1 : Stable (stack s) m (optionMem1 s m) :=
  by unfold optionMem1 store; exact (reflStable (stack s) m).word (v:=1) (stackSlot s 200 (by decide))

def optionMem (s : Cpu) (_q : Request) (m : Mem) := optionMem1 s m
theorem optionMemOk : Stable (stack s) m (optionMem s q m) := optionMemOk1

theorem optionStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 204 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) (fd : Word) (value : v.regs.rax = fd) :
    ∃ u, Single r b v (optionTrace b s) u ∧
      u.rip = api b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = resume b ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧ u.regs.r15 = fd ∧
      u.mem = outgoing s (optionMem s q m) (resume b) ∧
      u.regs.rdi = fd ∧
      u.regs.rsi = 6 ∧
      u.regs.rdx = 1 ∧
      u.regs.rcx = frame s+200 ∧
      u.regs.r8 = 4 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (localOnly (optionMemOk1 (s:=s) (m:=m)))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,optionMem1] at im1 w200
  have target := e.apiTarget
  simp [api,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=optionPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,optionPath,
    optionTrace,optionMem,outgoing,ip,live,stk,
    mem,im,resume,api,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,ptr,atSlot,
    value,k6,k7,k8,optionMem1,im1,
    w200,target,link,ret,readStored,push]

end Libp2p.ShellAcceptPending.X86_64.MacOS
