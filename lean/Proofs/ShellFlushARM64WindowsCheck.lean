import Proofs.ShellFlushARM64WindowsSend
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


variable {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


variable {nSent d x y : Word}

theorem widenCount (v : Word) :
    evalBitfield .W64 .SBFM v v 0 31 = signed32 v := by
  change (v >>> 0 &&& 4294967295#64 ||| ((if v.getLsbD 31 then 18446744073709551615#64
    else 0#64) &&& ~~~4294967295#64)) = _
  unfold signed32
  split <;> simp_all
theorem checkStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 96 m v) (c : cursor s nSent d x v) (out : signed32 (v.readReg64 .x0) = y) :
    ∃ u, Single b v (checkTrace b s) u ∧
      StateAt b s (if y = 18446744073709551615#64 then 108 else 120) m u ∧ cursor s nSent d x u ∧ u.readReg64 .x0 = y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec out ct ev nv dv err
  have cmp : y+1#64 = 0#64 ↔ y = 18446744073709551615#64 := by
    rw [← BitVec.eq_sub_iff_add_eq];rfl
  apply execute (xs:=checkPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    checkPath,checkTrace,ip,live,stk,mem,
    im,tp,vec,out,ct,ev,
    nv,dv,err,widenCount,cmp,cmn_z,
    BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709551615#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,out,ct,ev,nv,dv,err,widenCount,cmp,cmn_z,BitVec.sub_eq_iff_eq_add]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]
theorem negativeStep
    (e : Boundary b s q l) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 112 m v) (c : cursor s nSent d x v)
    (errWord : ((v.readReg64 .x0).setWidth 32).setWidth 64 = y) :
    ∃ u, Single b v (negativeTrace b s) u ∧
      StateAt b s 120 m u ∧ cursor s nSent d x u ∧ u.readReg64 .x0 = -y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec errWord ct ev nv dv err
  apply execute (xs:=negativePath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    negativePath,negativeTrace,ip,live,stk,mem,
    im,tp,vec,errWord,ct,ev,
    nv,dv,err]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]

end Libp2p.ShellFlush.ARM64.Windows
