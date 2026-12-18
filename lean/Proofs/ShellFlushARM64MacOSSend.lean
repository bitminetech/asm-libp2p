import Models.ShellFlushARM64MacOSNative
import Proofs.ShellFlushARM64MacOSControl
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


def outgoing (_s : State) (m : Memory) (_back : Word) :=
  m

variable {nSent d x : Word}

theorem sendStep (e : Boundary τ b s q l) (localMem : Stable (temporary τ s) s.mem m)
    (h : StateAt b s 72 m v) (c : cursor s nSent d x v) :
    ∃ u, Single b v (sendTrace b s) u ∧
      AtCall s (api b) (resume b) nSent d x u ∧
      u.mem = outgoing s m (resume b) ∧
      u.readReg64 .x0 = l.socket ∧
      u.readReg64 .x1 = payload s+nSent ∧
      u.readReg64 (.gpr 2) = d-nSent ∧
      u.readReg64 (.gpr 3) = 128 := by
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
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,g1,g2,g3,g30,reg j hj]

theorem errnoStep (e : Boundary τ b s q l) (localMem : Stable (temporary τ s) s.mem m)
    (h : StateAt b s 104 m v) (c : cursor s nSent d x v) :
    ∃ u, Single b v (errnoTrace b s) u ∧
      AtCall s (errnoBase b) (b+108) nSent d x u ∧
      u.mem = outgoing s m (b+108) := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  have safe := localOnly (q:=q) localMem
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ct ev nv dv err
  apply execute (xs:=errnoPath)
  simp only [AtCall]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    errnoPath,errnoTrace,outgoing,ct,ev,nv,
    dv,err,ip,live,stk,mem,
    im,resume,errnoBase,payload,BitVec.sub_eq_add_neg,tp,
    vec]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g30,reg j hj]

end Libp2p.ShellFlush.ARM64.MacOS
