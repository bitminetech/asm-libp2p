import Proofs.ShellAcceptPendingX86_64LinuxSearch
namespace Libp2p.ShellAcceptPending.X86_64.Linux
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

def outgoing (_s : Cpu) (m : Mem) (_back : Word) :=
  m

def acceptMem1 (s : Cpu) (m : Mem) := store (m) (frame s+word 176) (128)
theorem acceptMemOk1 : Stable (stack s) m (acceptMem1 s m) :=
  by unfold acceptMem1 store; exact (reflStable (stack s) m).word (v:=128) (stackSlot s 176 (by decide))

def acceptMem (s : Cpu) (_q : Request) (m : Mem) := acceptMem1 s m
theorem acceptMemOk : Stable (stack s) m (acceptMem s q m) := acceptMemOk1

theorem acceptStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 97 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) :
    ∃ u, Single r b v (acceptTrace b s) u ∧
      u.rip = acceptPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = frame s ∧
      u.rip + 2 = acceptRet b ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧
      u.mem = outgoing s (acceptMem s q m) (acceptRet b) ∧
      u.regs.rdi = q.listener ∧
      u.regs.rsi = desc s ∧
      u.regs.rdx = desc s+128 ∧
      u.regs.r10 = 526336 ∧
      u.regs.rax = 288 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w176 := (e.scratch 176 (by decide)).2
  have sl1 := thenWrite safe (localOnly (acceptMemOk1 (s:=s) (m:=m)))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,acceptMem1] at im1 w176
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
    k6,k7,k8,acceptMem1,im1,w176]

def optionMem1 (s : Cpu) (m : Mem) := store (m) (frame s+word 200) (1)
theorem optionMemOk1 : Stable (stack s) m (optionMem1 s m) :=
  by unfold optionMem1 store; exact (reflStable (stack s) m).word (v:=1) (stackSlot s 200 (by decide))

def optionMem (s : Cpu) (_q : Request) (m : Mem) := optionMem1 s m
theorem optionMemOk : Stable (stack s) m (optionMem s q m) := optionMemOk1

theorem optionStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 143 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) (fd : Word) (value : v.regs.rax = fd) :
    ∃ u, Single r b v (optionTrace b s) u ∧
      u.rip = api b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = frame s ∧
      u.rip + 2 = resume b ∧
      cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧ u.regs.r15 = fd ∧
      u.mem = outgoing s (optionMem s q m) (resume b) ∧
      u.regs.rdi = fd ∧
      u.regs.rsi = 6 ∧
      u.regs.rdx = 1 ∧
      u.regs.r10 = frame s+200 ∧
      u.regs.r8 = 4 ∧
      u.regs.rax = 54 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w200 := (e.scratch 200 (by decide)).2
  have sl1 := thenWrite safe (localOnly (optionMemOk1 (s:=s) (m:=m)))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,optionMem1] at im1 w200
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
    w200]

end Libp2p.ShellAcceptPending.X86_64.Linux
