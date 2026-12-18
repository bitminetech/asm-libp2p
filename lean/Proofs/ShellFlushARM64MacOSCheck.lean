import Proofs.ShellFlushARM64MacOSSend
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


variable {nSent d x y : Word}

theorem checkStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 96 m v) (c : cursor s nSent d x v) (out : v.readReg64 .x0 = y) :
    ∃ u, Single b v (checkTrace b s) u ∧
      StateAt b s (if y = 18446744073709551615#64 then 104 else 116) m u ∧ cursor s nSent d x u ∧ u.readReg64 .x0 = y := by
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
    nv,dv,err,cmp,cmn_z,BitVec.sub_eq_iff_eq_add]
  all_goals by_cases cond : y = 18446744073709551615#64 <;> simp [cond,word,BitVec.add_assoc,RegFile.write,ip,live,stk,mem,im,tp,vec,out,ct,ev,nv,dv,err,cmp,cmn_z,BitVec.sub_eq_iff_eq_add]
  all_goals exact ⟨reg,vec⟩
theorem negativeStep
    (e : Boundary τ b s q l) (safe : Stable (owned τ s q) s.mem m)
    (h : StateAt b s 108 m v) (c : cursor s nSent d x v)
    (ptr : v.readReg64 .x0 = τ) (errWord : ((m.read32 τ).setWidth 64) = y) :
    ∃ u, Single b v (negativeTrace b τ) u ∧
      StateAt b s 116 m u ∧ cursor s nSent d x u ∧ u.readReg64 .x0 = -y := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv,dv,err⟩ := c
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr ct ev nv dv err
  have read := safe.2.1 _ _ e.errnoRead
  apply execute (xs:=negativePath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,Held,
    negativePath,negativeTrace,ip,live,stk,mem,
    im,tp,vec,ptr,ct,ev,
    nv,dv,err,read,errWord]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j hj
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert hj;decide
    simp [RegFile.write,g0,reg j hj]

end Libp2p.ShellFlush.ARM64.MacOS
