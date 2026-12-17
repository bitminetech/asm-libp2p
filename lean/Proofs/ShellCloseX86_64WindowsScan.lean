import Proofs.ShellCloseX86_64WindowsEnter
namespace Libp2p.ShellClose.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


theorem flatStep {p d : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 36 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (linear : d = 0) (test : word n ≠ 21)  :
    ∃ u, Single r b v (flatTrace b p) u ∧
      StateAt b s 79 (invalidate store d m p) u ∧ cursor n (p+8) d u ∧
      u.regs.rdi = m.readSize .q p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e fit
  have w0 := access e fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  subst d
  change word n ≠ 21#64 at test
  have ok18 : canonical (b+79#64) = true := e.targets 79 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  simp [word,store,noneSocket] at ip num im1 g test
  apply execute (xs:=flatPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,flatPath,flatTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,w0,read,im1,invalidate,BitVec.sub_eq_iff_eq_add,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,test,g,ok18]

theorem gapStep {p d : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 36 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (linear : d = 0) (test : word n = 21)  :
    ∃ u, Single r b v (gapTrace b p) u ∧
      StateAt b s 79 (invalidate store d m p) u ∧ cursor n (p+8+32) d u ∧
      u.regs.rdi = m.readSize .q p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e fit
  have w0 := access e fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  subst d
  change word n = 21#64 at test
  have ok18 : canonical (b+79#64) = true := e.targets 79 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  simp [word,store,noneSocket] at ip num im1 g test
  apply execute (xs:=gapPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,gapPath,gapTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,w0,read,im1,invalidate,BitVec.sub_eq_iff_eq_add,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,test,g,ok18]

theorem recordStep {p d : Word} {n : Nat} {old : Mem}
    (e : Boundary r b s) (h : Good s old m)
    (state : StateAt b s 36 m v) (cur : cursor n p d v)
    (fit : Fits (context s) (size s).toNat p 8)
    (liveStep : d ≠ 0) (field : Fits (context s) (size s).toNat (p+16) 8) :
    ∃ u, Single r b v (recordTrace b p) u ∧
      StateAt b s 79 (invalidate store d m p) u ∧ cursor n (p+d) d u ∧
      u.regs.rdi = m.readSize .q p ∧
      Good s (invalidate store d old p) (invalidate store d m p) := by
  obtain ⟨ip,live,stk,held,mem⟩ := state
  obtain ⟨ptr,num,inc⟩ := cur
  have im := loaded e h.stable
  have read := readAccess e fit
  have w0 := access e fit
  have g := h.word (v:=noneSocket) e fit
  have im1 := loaded e g.stable
  change d ≠ 0#64 at liveStep
  have w16 := access e field
  have g2 := g.word (v:=0) e field
  have im2 := loaded e g2.stable
  have ok16 : canonical (b+68#64) = true := e.targets 68 (by decide)
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8⟩ := held
  simp [word,store,noneSocket] at ip num im1 g w16 g2 im2
  apply execute (xs:=recordPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,noneSocket,recordPath,recordTrace,ip,
    live,stk,mem,ptr,num,inc,
    im,w0,read,im1,invalidate,BitVec.sub_eq_iff_eq_add,
    k0,k1,k2,k3,k4,k5,
    k6,k7,k8,w16,g2,im2,
    liveStep,ok16]

end Libp2p.ShellClose.X86_64.Windows
