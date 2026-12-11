import Proofs.ByteComparisonRISCV64Prefix

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def restoreLinkState (base ra : Address) (s : Machine) : Machine :=
  put (put (staged base 21 s) .x1 ra) .PC (sequentialTarget base 21)

set_option Elab.async false
set_option maxRecDepth 4000
theorem stackSuffix {p : Placement} {base sp ra : Address} {s t : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base 21))
    (pointer : t.regs.get? .x2 = some (sp + (-16))) (returnEven : Sail.BitVec.access ra 0 = 0#1)
    (protectedStack : stackRegion sp ∈ regions) (span : Span (stackRegion sp) (linkSlot sp) 8)
    (grant : ReadGrant p s (linkSlot sp))
    (saved : extend_value false (mappedBytes (p.view t) (linkSlot sp) 8) = ra) :
    let a := restoreLinkState base ra t
    let b := stackStep base 22 a sp
    let u := redirect base 23 ra b
    LocalAt p base regions 21 t a ∧ LocalAt p base regions 22 a b ∧ LocalAt p base regions 23 b u ∧ Frame p writes s u ∧
      u.regs.get? .PC = some ra ∧ u.regs.get? .x1 = some ra ∧ u.regs.get? .x2 = some sp := by
  intro a b u
  let m := staged base 21 t
  have readStack (v : Machine) (same : v.regs = t.regs) :
      (rX_bits (.Regidx 2)).run (staged base 21 v) = .ok (sp + (-16)) (staged base 21 v) := by
    apply readSP
    exact (read_put_other v .nextPC .x2 _ (by decide)).trans
      ((congrArg (fun regs => regs.get? .x2) same).trans pointer)
  have stagedSP : m.regs.get? .x2 = some (sp + (-16)) :=
    (read_put_other t .nextPC .x2 _ (by decide)).trans pointer
  have addr : sp + (-16#64) + sign_extend (m := 64) (8 : BitVec 12) = linkSlot sp := by
    rw [linkSlot, BitVec.sub_eq_add_neg]
    rfl
  have load : LocalAt p base regions 21 t a :=
    (frame.context boundary loaded valid even).localLoad boundary pc (reg := .x1) LoadSite.savedLink protectedStack
      span grant addr readStack id ra saved (fun u => writeRA u ra) (by decide)
  have frameA : Frame p writes s a :=
    (((frame.stage base 21).trans (Frame.putLocal p writes m .x1 rfl ra)).trans
      (Frame.putLocal p writes _ .PC rfl _))
  have pcA : a.regs.get? .PC = some (sitePC base 22) := by
    have h : sequentialTarget base 21 = sitePC base 22 := by
      change base + 72#64 + 2#64 = base + 74#64
      rw [BitVec.add_assoc]
      rfl
    exact (read_put _ _ _).trans (congrArg some h)
  have spA : a.regs.get? .x2 = some (sp + (-16)) :=
    (read_put_other _ .PC .x2 _ (by decide)).trans
      ((read_put_other m .x1 .x2 _ (by decide)).trans stagedSP)
  have restored : sp + (-16#64) + 16#64 = sp := by
    rw [BitVec.add_assoc]
    exact BitVec.add_zero _
  have adjustment := (frameA.context boundary loaded valid even).localStack (regions := regions)
    boundary pcA (op := fun word => word + 16#64) Immediate.release spA
  have adjusted : LocalAt p base regions 22 a b := by
    change LocalAt p base regions 22 a (stackStep base 22 a (sp + (-16#64) + 16#64)) at adjustment
    rw [restored] at adjustment
    exact adjustment
  have frameB : Frame p writes s b := frameA.stackStep base 22 sp
  have pcB : b.regs.get? .PC = some (sitePC base 23) := by
    have h : sequentialTarget base 22 = sitePC base 23 := by
      change base + 74#64 + 2#64 = base + 76#64
      rw [BitVec.add_assoc]
      rfl
    exact (stackStep_pc base 22 a sp).trans (congrArg some h)
  have lrB : b.regs.get? .x1 = some ra :=
    (stackStep_link base 22 a sp).trans
      ((read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _))
  have fetchReturn : LocalAt p base regions 23 b u :=
    (frameB.context boundary loaded valid even).localReturn boundary pcB lrB returnEven
  have frameU : Frame p writes s u :=
    ((frameB.stage base 23).trans (Frame.putLocal p writes _ .nextPC rfl ra)).trans
      (Frame.putLocal p writes _ .PC rfl ra)
  have preserved (r : Register) (pcOther : r ≠ .PC) (nextOther : r ≠ .nextPC) :
      u.regs.get? r = b.regs.get? r :=
    (read_put_other _ .PC r _ pcOther).trans
      ((read_put_other _ .nextPC r _ nextOther).trans (read_put_other _ .nextPC r _ nextOther))
  exact ⟨load, adjusted, fetchReturn, frameU, read_put _ _ _,
    (preserved .x1 (by decide) (by decide)).trans lrB,
    (preserved .x2 (by decide) (by decide)).trans (stackStep_stack base 22 a sp)⟩

end Libp2p.ByteComparison.RISCV64
