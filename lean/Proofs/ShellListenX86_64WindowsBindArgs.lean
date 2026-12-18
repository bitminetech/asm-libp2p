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

def sockaddrMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (sockaddrRet b)
theorem sockaddrMemOk : Stable (Workspace s) m (sockaddrMem b s q m) := by
  unfold sockaddrMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem sockaddrStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 219 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (sockaddrTrace b s) u ∧
      u.rip = sockaddrPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = sockaddrRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = sockaddrMem b s q m ∧
      u.regs.rdi = input s ∧
      u.regs.rsi = desc s ∧
      u.regs.rdx = desc s+128 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.sockaddrTarget
  simp [sockaddrPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=sockaddrPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,sockaddrPath,
    sockaddrTrace,sockaddrMem,ip,live,stk,mem,
    im,sockaddrRet,sockaddrPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,target,link,ret,readStored,push]

def bindSocketMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (bindSocketRet b)
theorem bindSocketMemOk : Stable (Workspace s) m (bindSocketMem b s q m) := by
  unfold bindSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem bindSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 240 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (bindSocketTrace b s) u ∧
      u.rip = bindSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = bindSocketRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = bindSocketMem b s q m ∧
      u.regs.rcx = fd ∧
      u.regs.rdx = desc s ∧
      u.regs.r8 = m.readSize .q (desc s+128) := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have readLen := ((e.scratch 176 (by decide)).1)
  simp [word,BitVec.add_assoc,store,] at readLen
  have target := e.bindSocketTarget
  simp [bindSocketPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=bindSocketPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,bindSocketPath,
    bindSocketTrace,bindSocketMem,ip,live,stk,mem,
    im,bindSocketRet,bindSocketPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,readLen,target,link,ret,readStored,
    push]

def listenSocketMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (listenSocketRet b)
theorem listenSocketMemOk : Stable (Workspace s) m (listenSocketMem b s q m) := by
  unfold listenSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem listenSocketStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 265 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (listenSocketTrace b s) u ∧
      u.rip = listenSocketPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = listenSocketRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = listenSocketMem b s q m ∧
      u.regs.rcx = fd ∧
      u.regs.rdx = 1024 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.listenSocketTarget
  simp [listenSocketPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=listenSocketPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,listenSocketPath,
    listenSocketTrace,listenSocketMem,ip,live,stk,mem,
    im,listenSocketRet,listenSocketPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,target,link,ret,readStored,push]

def localNameMem1 (s : Cpu) (_q : Request) (m : Mem) := store (m) (frame s+word 176) (128)
theorem localNameMemOk1 : Stable (Workspace s) m (localNameMem1 s q m) :=
  by unfold localNameMem1 store; exact (reflStable (Workspace s) m).word (v:=128) (spaceSlot s 176 (by decide) (by decide))

def localNameMem (b : Word) (s : Cpu) (q : Request) (m : Mem) := store (localNameMem1 s q m) (link s) (localNameRet b)
theorem localNameMemOk : Stable (Workspace s) m (localNameMem b s q m) := by
  unfold localNameMem
  have st : Stable (Workspace s) m (localNameMem1 s q m) := localNameMemOk1
  unfold store; exact st.word (linkInside s)

theorem localNameStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 282 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (localNameTrace b s) u ∧
      u.rip = localNamePC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = localNameRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = localNameMem b s q m ∧
      u.regs.rcx = fd ∧
      u.regs.rdx = desc s ∧
      u.regs.r8 = desc s+128 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have w176 := (e.scratch 176 (by decide)).2
  have sl1 := thenWrite safe (widen (localNameMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,localNameMem1] at im1 w176
  have target := e.localNameTarget
  simp [localNamePC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=localNamePath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,localNamePath,
    localNameTrace,localNameMem,ip,live,stk,mem,
    im,localNameRet,localNamePC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,localNameMem1,im1,w176,target,link,
    ret,readStored,push]

def addressMem (b : Word) (s : Cpu) (_q : Request) (m : Mem) := store (m) (link s) (addressRet b)
theorem addressMemOk : Stable (Workspace s) m (addressMem b s q m) := by
  unfold addressMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  unfold store; exact st.word (linkInside s)

theorem addressStep (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 319 m v) (c : cursor s q v) (fd : Word) (val : v.regs.r14 = fd) :
    ∃ u, Single r b v (addressTrace b s) u ∧
      u.rip = addressPC b ∧ u.ms = none ∧ Held s u ∧ u.regs.rsp = link s ∧
      ret u = addressRet b ∧ cursor s q u ∧ u.regs.r14 = fd ∧
      u.mem = addressMem b s q m ∧
      u.regs.rdi = desc s ∧
      u.regs.rsi = desc s+128 ∧
      u.regs.rdx = result s+8 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  have target := e.addressTarget
  simp [addressPC,BitVec.sub_eq_add_neg] at target
  have push := e.linkW
  simp [link,BitVec.sub_eq_add_neg] at push
  apply execute (xs:=addressPath) e
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,addressPath,
    addressTrace,addressMem,ip,live,stk,mem,
    im,addressRet,addressPC,desc,BitVec.sub_eq_add_neg,BitVec.add_assoc,
    ct,ev,nv,val,k6,k7,
    k8,target,link,ret,readStored,push]

end Libp2p.ShellListen.X86_64.Windows
