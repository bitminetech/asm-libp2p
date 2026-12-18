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

def openSocketMem (_b : Word) (_s : State) (_q : Request) (m : Memory) := m
theorem openSocketMemOk : Stable (Workspace s) m (openSocketMem b s q m) := by
  unfold openSocketMem
  have st : Stable (Workspace s) m (m) := reflStable _ _
  exact st

theorem openSocketStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 80 m v) (c : cursor s q v) (dom : v.readReg64 .x0 = family .linux q) :
    ∃ u, Single b v (openSocketTrace b s) u ∧
      u.pc = openSocketPC b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.pc + 4 = openSocketRet b ∧ cursor s q u ∧ u.readReg64 (.gpr 22) = family .linux q ∧
      u.mem = openSocketMem b s q m ∧
      u.readReg64 .x0 = family .linux q ∧
      u.readReg64 .x1 = 526337 ∧
      u.readReg64 (.gpr 2) = 0 ∧
      u.readReg64 (.gpr 8) = 198 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dom
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  simp [State.spAligned] at al
  apply execute (xs:=openSocketPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    openSocketPath,openSocketTrace,openSocketMem,ip,live,stk,
    mem,im,openSocketRet,openSocketPC,desc,BitVec.sub_eq_add_neg,
    BitVec.add_assoc,ct,ev,nv,dom,tp,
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
