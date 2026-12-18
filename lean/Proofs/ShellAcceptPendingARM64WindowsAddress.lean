import Proofs.ShellAcceptPendingARM64WindowsWrites
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : Request}


variable {dest slot fd : Word}

def callMemory (_s : State) (m : Memory) (_back : Word) :=
  m

theorem addressStep (e : Boundary b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 176 m v) (c : cursor s q v)
    (pointed : v.readReg64 (.gpr 23) = dest) (atSlot : v.readReg64 (.gpr 22) = slot) (val : v.readReg64 (.gpr 24) = fd) :
    ∃ u, Single b v (addressTrace b s) u ∧
      u.pc = addressBase b ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
      u.readReg64 .lr = b+192 ∧
      cursor s q u ∧ u.readReg64 (.gpr 23) = dest ∧ u.readReg64 (.gpr 22) = slot ∧ u.readReg64 (.gpr 24) = fd ∧
      u.mem = callMemory s m (b+192) ∧
      u.readReg64 .x0 = desc s ∧
      u.readReg64 .x1 = desc s+128 ∧
      u.readReg64 (.gpr 2) = dest+24 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv⟩ := c
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv atSlot pointed val
  apply execute (xs:=addressPath)
  simp only [cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    addressPath,addressTrace,ip,live,stk,mem,
    ct,ev,nv,atSlot,pointed,val,
    im,addressBase,desc,callMemory,BitVec.sub_eq_add_neg,tp,
    vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g24 : j ≠ 24#5 := by intro hz;subst j;revert hj;decide
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g24,g0,g1,g2,g30,reg j hj]

end Libp2p.ShellAcceptPending.ARM64.Windows
