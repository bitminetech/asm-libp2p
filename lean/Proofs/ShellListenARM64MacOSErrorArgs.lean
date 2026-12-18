import Proofs.ShellListenARM64MacOSBranches
namespace Libp2p.ShellListen.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}

def lastErrorMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem lastErrorMemOk : Stable (Workspace s) m (lastErrorMem b s q m) := by
  unfold lastErrorMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem lastErrorStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 352 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (lastErrorTrace b s) u ∧
      u.pc = lastErrorPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = lastErrorRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = lastErrorMem b s q m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=lastErrorPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    lastErrorPath,lastErrorTrace,lastErrorMem,ip,live,stk,
    mem,im,lastErrorRet,lastErrorPC,desc,BitVec.sub_eq_add_neg,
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

def closeSocketMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem closeSocketMemOk : Stable (Workspace s) m (closeSocketMem b s q m) := by
  unfold closeSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem closeSocketStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 356 m v) (c : cursor s q v) (fd : Word) (val : v.readReg64 (.gpr 24) = fd) (ptr : v.readReg64 .x0 = q.errnoCell)
    (rd : m.canRead q.errnoCell 4 = true) :
    ∃ u, Single b v (closeSocketTrace b s q.errnoCell) u ∧
      u.pc = closeSocketPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = closeSocketRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 24) = fd ∧ u.readReg64 (.gpr 23) = (m.read32 q.errnoCell).setWidth 64 ∧
      u.mem = closeSocketMem b s q m ∧
      u.readReg64 .x0 = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv val ptr
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=closeSocketPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    closeSocketPath,closeSocketTrace,closeSocketMem,ip,live,stk,
    mem,im,closeSocketRet,closeSocketPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,val,ptr,
    tp,vec,rd,al]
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

end Libp2p.ShellListen.ARM64.MacOS
