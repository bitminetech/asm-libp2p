import Models.ShellFlushARM64LinuxNative
import Proofs.ShellFlushARM64LinuxControl
namespace Libp2p.ShellFlush.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def outgoing (_s : State) (m : Memory) (_back : Word) :=
  m

variable {nSent d x : Word}

theorem sendStep (e : Boundary b s q l) (localMem : Stable (stack s) s.mem m)
    (h : StateAt b s 72 m v) (c : cursor s nSent d x v) :
    ∃ u, Single b v (sendTrace b s) u ∧
      AtCall s (api b) (resume b) nSent d x u ∧
      u.mem = outgoing s m (resume b) ∧
      u.readReg64 .x0 = l.socket ∧
      u.readReg64 .x1 = payload s+nSent ∧
      u.readReg64 (.gpr 2) = d-nSent ∧
      u.readReg64 (.gpr 3) = 16448 ∧
      u.readReg64 (.gpr 4) = 0 ∧
      u.readReg64 (.gpr 5) = 0 ∧
      u.readReg64 (.gpr 8) = 206 := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  have safe := localOnly (q:=q) localMem
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv err
  have read := safe.2.1 _ _ (e.read 0 (by decide))
  have sock := localRead e localMem 0 (by decide)
  simp [word,e.socket] at read sock
  apply execute (xs:=sendPath)
  simp only [AtCall]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    sendPath,sendTrace,outgoing,ct,ev,nv,
    dv,err,ip,live,stk,mem,
    im,resume,api,payload,BitVec.sub_eq_add_neg,tp,
    vec,read,sock]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert hj;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert hj;decide
    have g3 : j ≠ 3#5 := by intro hz;subst j;revert hj;decide
    have g4 : j ≠ 4#5 := by intro hz;subst j;revert hj;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert hj;decide
    have g8 : j ≠ 8#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g4,g5,g8,reg j hj]

end Libp2p.ShellFlush.ARM64.Linux
