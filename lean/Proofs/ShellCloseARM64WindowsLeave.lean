import Proofs.ShellCloseARM64WindowsWalk
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


def Restorable (s : State) (m : Memory) :=
  m.read64 (frame s) = s.readReg64 .x29 ∧ m.read64 (frame s+8) = s.readReg64 .lr

theorem leave (e : Boundary b s) (h : StateAt b s 152 m v)
    (safe : Stable (owned s) s.mem m) (restore : Restorable s m) :
    ∃ u, Single b v (leaveTrace b s) u ∧ Preserved s u ∧ u.readReg64 .x0 = 0 ∧ u.mem = m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec
  obtain ⟨fp,lr⟩ := restore
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (aligned e)
  have rd0 := safe.2.1 _ _ (e.scratch 0 (by decide)).1
  have rd8 := safe.2.1 _ _ (e.scratch 8 (by decide)).1
  simp [word,frame,BitVec.sub_eq_add_neg,State.spAligned,Reg.lr,Reg.x29,
    State.readReg64,RegFile.read,BitVec.add_assoc] at al rd0 rd8 fp lr stk
  apply execute (xs:=leavePath)
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    leavePath,leaveTrace,ip,live,stk,mem,
    im,Preserved,frame,BitVec.sub_eq_add_neg,Kept,al,
    rd0,rd8,fp,lr,tp]
  refine ⟨?_,vec⟩
  intro j lo hi
  by_cases eq : j = 29#5
  · subst j; rfl
  have high : j.toNat ≤ 28 := by
    have : j.toNat ≠ 29 := fun h => eq (BitVec.eq_of_toNat_eq h)
    omega
  have g30 : j ≠ 30#5 := by intro h; subst j; revert hi; decide
  have g0 : j ≠ 0#5 := by intro h; subst j; revert lo; decide
  simp [eq,g30,g0,reg j lo high]

end Libp2p.ShellClose.ARM64.Windows
