import Proofs.ShellBindARM64LinuxBranches
namespace Libp2p.ShellBind.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

def v6Mem1 (s : State) (_q : Request) (m : Memory) := store (m) (frame s+word 200) (1)
theorem v6MemOk1 : Stable (Workspace s) m (v6Mem1 s q m) :=
  by unfold v6Mem1 store; exact (reflStable (Workspace s) m).word (v:=1) (spaceSlot s 200 (by decide) (by decide))

def v6Mem (_b : Word) (s : State) (q : Request) (m : Memory) := v6Mem1 s q m
theorem v6MemOk : Stable (Workspace s) m (v6Mem b s q m) := by
  unfold v6Mem
  have st : Stable (Workspace s) m (v6Mem1 s q m) := v6MemOk1
  exact st

theorem v6Step (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 124 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (v6Trace b s) u ∧
      u.pc = v6PC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = v6Ret b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = v6Mem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = 41 ∧
      u.readReg64 (.gpr 2) = 26 ∧
      u.readReg64 (.gpr 3) = frame s+200 ∧
      u.readReg64 (.gpr 4) = 4 ∧
      u.readReg64 (.gpr 8) = 208 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have w200 := (e.scratch 200 (by decide)).2
  rw [← safe.2.2.1] at w200
  have sl1 := thenWrite safe (widen (v6MemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,v6Mem1] at im1 w200
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=v6Path)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    v6Path,v6Trace,v6Mem,ip,live,stk,
    mem,im,v6Ret,v6PC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,v6Mem1,im1,w200,al]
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

def recvBufMem1 (s : State) (_q : Request) (m : Memory) := store (m) (frame s+word 200) (4194304)
theorem recvBufMemOk1 : Stable (Workspace s) m (recvBufMem1 s q m) :=
  by unfold recvBufMem1 store; exact (reflStable (Workspace s) m).word (v:=4194304) (spaceSlot s 200 (by decide) (by decide))

def recvBufMem (_b : Word) (s : State) (q : Request) (m : Memory) := recvBufMem1 s q m
theorem recvBufMemOk : Stable (Workspace s) m (recvBufMem b s q m) := by
  unfold recvBufMem
  have st : Stable (Workspace s) m (recvBufMem1 s q m) := recvBufMemOk1
  exact st

theorem recvBufStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 160 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (recvBufTrace b s) u ∧
      u.pc = recvBufPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = recvBufRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = recvBufMem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = 1 ∧
      u.readReg64 (.gpr 2) = 8 ∧
      u.readReg64 (.gpr 3) = frame s+200 ∧
      u.readReg64 (.gpr 4) = 4 ∧
      u.readReg64 (.gpr 8) = 208 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have w200 := (e.scratch 200 (by decide)).2
  rw [← safe.2.2.1] at w200
  have sl1 := thenWrite safe (widen (recvBufMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,recvBufMem1] at im1 w200
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=recvBufPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    recvBufPath,recvBufTrace,recvBufMem,ip,live,stk,
    mem,im,recvBufRet,recvBufPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,recvBufMem1,im1,w200,al]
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

def sendBufMem1 (s : State) (_q : Request) (m : Memory) := store (m) (frame s+word 200) (4194304)
theorem sendBufMemOk1 : Stable (Workspace s) m (sendBufMem1 s q m) :=
  by unfold sendBufMem1 store; exact (reflStable (Workspace s) m).word (v:=4194304) (spaceSlot s 200 (by decide) (by decide))

def sendBufMem (_b : Word) (s : State) (q : Request) (m : Memory) := sendBufMem1 s q m
theorem sendBufMemOk : Stable (Workspace s) m (sendBufMem b s q m) := by
  unfold sendBufMem
  have st : Stable (Workspace s) m (sendBufMem1 s q m) := sendBufMemOk1
  exact st

theorem sendBufStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 196 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (sendBufTrace b s) u ∧
      u.pc = sendBufPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = sendBufRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = sendBufMem b s q m ∧
      u.readReg64 .x0 = fd ∧
      u.readReg64 .x1 = 1 ∧
      u.readReg64 (.gpr 2) = 7 ∧
      u.readReg64 (.gpr 3) = frame s+200 ∧
      u.readReg64 (.gpr 4) = 4 ∧
      u.readReg64 (.gpr 8) = 208 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have w200 := (e.scratch 200 (by decide)).2
  rw [← safe.2.2.1] at w200
  have sl1 := thenWrite safe (widen (sendBufMemOk1 (s:=s) (q:=q) (m:=m)) (fun _ hit => .inl hit.1))
  have im1 := loaded e sl1
  simp [word,BitVec.add_assoc,store,sendBufMem1] at im1 w200
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=sendBufPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    sendBufPath,sendBufTrace,sendBufMem,ip,live,stk,
    mem,im,sendBufRet,sendBufPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,tp,
    vec,sendBufMem1,im1,w200,al]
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

end Libp2p.ShellBind.ARM64.Linux
