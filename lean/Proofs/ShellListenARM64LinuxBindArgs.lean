import Proofs.ShellListenARM64LinuxBranches
namespace Libp2p.ShellListen.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

def sockaddrMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem sockaddrMemOk : Stable (Workspace s) m (sockaddrMem b s q m) := by
  unfold sockaddrMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem sockaddrStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 196 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (sockaddrTrace b s) u ∧
      u.pc = sockaddrPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = sockaddrRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = sockaddrMem b s q m ∧
      u.readReg64 .x0 = input s ∧
      u.readReg64 .x1 = desc s ∧
      u.readReg64 (.gpr 2) = desc s+128 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=sockaddrPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    sockaddrPath,sockaddrTrace,sockaddrMem,ip,live,stk,
    mem,im,sockaddrRet,sockaddrPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

def bindSocketMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem bindSocketMemOk : Stable (Workspace s) m (bindSocketMem b s q m) := by
  unfold bindSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem bindSocketStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 212 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (bindSocketTrace b s) u ∧
      u.pc = bindSocketPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = bindSocketRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = bindSocketMem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = desc s ∧
      u.readReg64 (.gpr 2) = m.read64 (desc s+128) ∧
      u.readReg64 (.gpr 8) = 200 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have readLen := safe.2.1 _ _ ((e.scratch 192 (by decide)).1)
  simp [word,BitVec.add_assoc,store,] at readLen
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=bindSocketPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    bindSocketPath,bindSocketTrace,bindSocketMem,ip,live,stk,
    mem,im,bindSocketRet,bindSocketPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,readLen,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

def listenSocketMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem listenSocketMemOk : Stable (Workspace s) m (listenSocketMem b s q m) := by
  unfold listenSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem listenSocketStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 240 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (listenSocketTrace b s) u ∧
      u.pc = listenSocketPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = listenSocketRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = listenSocketMem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = 1024 ∧
      u.readReg64 (.gpr 8) = 201 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=listenSocketPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    listenSocketPath,listenSocketTrace,listenSocketMem,ip,live,stk,
    mem,im,listenSocketRet,listenSocketPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

def localNameMem1 (s : State) (_q : Request) (m : Memory) := store (m) (frame s+word 192) (128)
theorem localNameMemOk1 : Stable (Workspace s) m (localNameMem1 s q m) :=
  by unfold localNameMem1 store; exact (reflStable (Workspace s) m).word (v:=128) (spaceSlot s 192 (by decide) (by decide))

def localNameMem (_b : Word) (s : State) (q : Request) (m : Memory) := localNameMem1 s q m
theorem localNameMemOk : Stable (Workspace s) m (localNameMem b s q m) := by
  unfold localNameMem
  have st : Stable (Workspace s) m (localNameMem1 s q m) := localNameMemOk1
  exact st

theorem localNameStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 264 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (localNameTrace b s) u ∧
      u.pc = localNamePC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = localNameRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = localNameMem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = desc s ∧
      u.readReg64 (.gpr 2) = desc s+128 ∧
      u.readReg64 (.gpr 8) = 204 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have w192 := (e.scratch 192 (by decide)).2
  rw [← safe.2.2.1] at w192
  have sl1 := thenWrite safe (widen (localNameMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,localNameMem1] at im1 w192
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=localNamePath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    localNamePath,localNameTrace,localNameMem,ip,live,stk,
    mem,im,localNameRet,localNamePC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,localNameMem1,im1,w192,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

def addressMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem addressMemOk : Stable (Workspace s) m (addressMem b s q m) := by
  unfold addressMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem addressStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 300 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (addressTrace b s) u ∧
      u.pc = addressPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = addressRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = addressMem b s q m ∧
      u.readReg64 .x0 = desc s ∧
      u.readReg64 .x1 = desc s+128 ∧
      u.readReg64 (.gpr 2) = result s+8 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=addressPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    addressPath,addressTrace,addressMem,ip,live,stk,
    mem,im,addressRet,addressPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,al]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert hj;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert hj;decide
    have g22 : j ≠ 22#5 := by intro hz;subst j;revert hj;decide
    have g23 : j ≠ 23#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g8,g9,g10,g22,g23,g30,reg j hj]

end Libp2p.ShellListen.ARM64.Linux
