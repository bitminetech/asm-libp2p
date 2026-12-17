import Proofs.ShellCloseARM64WindowsEnter
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory}


theorem flatStep {p d : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 32 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (linear : d = 0) (test : word n ≠ 21)  :
    ∃ u, Single b v (flatTrace b p) u ∧
      StateAt b s 76 (invalidate store d m p) u ∧ cursor n (p+8) d u ∧
      u.readReg64 .x0 = m.read64 p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e h.stable fit
  have w0 := access e h.stable fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  subst d
  change word n ≠ 21#64 at test
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc
  simp [word,store,noneSocket] at ip num im1 g test
  apply execute (xs:=flatPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    flatPath,flatTrace,ip,live,stk,mem,
    ptr,num,inc,im,w0,read,
    im1,invalidate,BitVec.sub_eq_iff_eq_add,tp,vec,test,
    g]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g5,g6,reg j lo hi]

theorem gapStep {p d : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 32 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (linear : d = 0) (test : word n = 21)  :
    ∃ u, Single b v (gapTrace b p) u ∧
      StateAt b s 76 (invalidate store d m p) u ∧ cursor n (p+8+32) d u ∧
      u.readReg64 .x0 = m.read64 p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e h.stable fit
  have w0 := access e h.stable fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  subst d
  change word n = 21#64 at test
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc
  simp [word,store,noneSocket] at ip num im1 g test
  apply execute (xs:=gapPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    gapPath,gapTrace,ip,live,stk,mem,
    ptr,num,inc,im,w0,read,
    im1,invalidate,BitVec.sub_eq_iff_eq_add,tp,vec,test,
    g]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g5,g6,reg j lo hi]

theorem recordStep {p d : Word} {n : Nat} {old : Memory}
    (e : Boundary b s) (h : Good s old m)
    (state : StateAt b s 32 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (liveStep : d ≠ 0) (field : Fits (context s) (size s).toNat (p+16) 8) :
    ∃ u, Single b v (recordTrace b p) u ∧
      StateAt b s 76 (invalidate store d m p) u ∧ cursor n (p+d) d u ∧
      u.readReg64 .x0 = m.read64 p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e h.stable fit
  have w0 := access e h.stable fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  change d ≠ 0#64 at liveStep
  have w16 := access e g.stable field
  have g2 := g.word (v:=0) e field
  have im2 := loaded e g2.stable
  obtain ⟨reg,vec,tp⟩ := held
  simp [State.readReg64,RegFile.read,State.readVReg128,Reg.x1,Reg.x0,Reg.x29,Reg.lr] at reg vec ptr num inc
  simp [word,store,noneSocket] at ip num im1 g w16 g2 im2
  apply execute (xs:=recordPath)
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,scalar,r64,accesses,
    instructions,PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,allowed,evalAddrMode,MemWidth.bytes,address,State.readReg64,
    RegFile.read,State.readVReg128,State.spAligned,Reg.lr,Reg.x29,Reg.x0,
    Reg.x1,Held,word,BitVec.add_assoc,store,noneSocket,
    recordPath,recordTrace,ip,live,stk,mem,
    ptr,num,inc,im,w0,read,
    im1,invalidate,BitVec.sub_eq_iff_eq_add,tp,vec,w16,
    g2,im2,liveStep]
  all_goals refine ⟨?_,vec⟩
  all_goals
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g5 : j ≠ 5#5 := by intro hz;subst j;revert lo hi;decide
    have g6 : j ≠ 6#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g5,g6,reg j lo hi]

end Libp2p.ShellClose.ARM64.Windows
