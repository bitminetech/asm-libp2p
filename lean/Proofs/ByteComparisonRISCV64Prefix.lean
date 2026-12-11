import Proofs.ByteComparisonRISCV64LocalMemory

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite patchWord)

def stackRegion (sp : Address) : Region := ⟨sp - 16, 16⟩

def linkSlot (sp : Address) : Address := sp - 16 + 8

def saveLinkState (p : Placement) (base sp ra : Address) (s : Machine) : Machine :=
  put (patchWord (staged base 1 (stackStep base 0 s (sp + (-16))))
    (p.physical (linkSlot sp)) ra) .PC (sequentialTarget base 1)

structure StackSave (p : Placement) (base sp : Address) (s : Machine)
    (writes : List Region) : Prop where
  allowed : stackRegion sp ∈ writes
  access : ∀ t, Stable p s t → OrdinaryWordWrite t (linkSlot sp) (p.physical (linkSlot sp))
  span : Span (stackRegion sp) (linkSlot sp) 8
  aligned : (linkSlot sp).toNat % 8 = 0
  contiguous : ∀ i < 8, p.physical (linkSlot sp + BitVec.ofNat 64 i) =
    p.physical (linkSlot sp) + BitVec.ofNat 64 i
  ordinary : ∀ a, (stackRegion sp).Contains a → p.ordinary (p.physical a)

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 80000 in
theorem stackPrefix {p : Placement} {base sp ra : Address} {s : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (save : StackSave p base sp s writes)
    (protectedStack : stackRegion sp ∈ regions) (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : s.regs.get? .PC = some (sitePC base 0))
    (pointer : s.regs.get? .x2 = some sp) (link : s.regs.get? .x1 = some ra) :
    let a := stackStep base 0 s (sp + (-16))
    let b := saveLinkState p base sp ra s
    LocalAt p base regions 0 s a ∧ LocalAt p base regions 1 a b ∧ Frame p writes s b ∧
      b.regs.get? .PC = some (sitePC base 2) ∧ b.regs.get? .x2 = some (sp + (-16)) ∧
      b.regs.get? .x1 = some ra := by
  intro a b
  let init : Frame p writes s s := ⟨Stable.refl p s, fun _ _ => rfl⟩
  have frameA : Frame p writes s a := init.stackStep base 0 _
  have step01 : sequentialTarget base 0 = sitePC base 1 := by
    change base + 0#64 + 2#64 = base + 2#64
    rw [BitVec.add_zero]
  have pcA : a.regs.get? .PC = some (sitePC base 1) :=
    (stackStep_pc base 0 s _).trans (congrArg some step01)
  have first : LocalAt p base regions 0 s a :=
    (init.context boundary loaded valid even).localStack boundary pc
      (op := fun word => word + (-16#64)) Immediate.allocate pointer
  let m := staged base 1 a
  have readStack (v : Machine) (same : v.regs = a.regs) :
      (rX_bits (.Regidx 2)).run (staged base 1 v) = .ok (sp + (-16)) (staged base 1 v) := by
    apply readSP
    exact (read_put_other v .nextPC .x2 _ (by decide)).trans
      ((congrArg (fun regs => regs.get? .x2) same).trans (stackStep_stack base 0 s _))
  have readLink (v : Machine) (same : v.regs = a.regs) :
      (rX_bits (.Regidx 1)).run (staged base 1 v) = .ok ra (staged base 1 v) := by
    apply readRA
    exact (read_put_other v .nextPC .x1 _ (by decide)).trans
      ((congrArg (fun regs => regs.get? .x1) same).trans ((stackStep_link base 0 s _).trans link))
  have spM : m.regs.get? .x2 = some (sp + (-16)) :=
    (read_put_other a .nextPC .x2 _ (by decide)).trans (stackStep_stack base 0 s _)
  have raM : m.regs.get? .x1 = some ra :=
    (read_put_other a .nextPC .x1 _ (by decide)).trans ((stackStep_link base 0 s _).trans link)
  have addr : sp + (-16#64) + sign_extend (m := 64) (8 : BitVec 12) = linkSlot sp := by
    rw [linkSlot, BitVec.sub_eq_add_neg]
    rfl
  have frameM := frameA.stage base 1
  have second : LocalAt p base regions 1 a b :=
    (frameA.context boundary loaded valid even).localStore boundary pcA StoreSite.saveLink
      protectedStack save.span ⟨save.access, save.aligned, save.contiguous⟩ addr readStack readLink
  have frameStore : Frame p writes s (patchWord m (p.physical (linkSlot sp)) ra) := frameM.patchWord save.allowed save.contiguous save.ordinary ra save.span
  have frameB : Frame p writes s b := frameStore.trans (Frame.putLocal p writes _ .PC rfl _)
  have pcB : b.regs.get? .PC = some (sitePC base 2) := by
    have next : sequentialTarget base 1 = sitePC base 2 := by
      change base + 2#64 + 2#64 = base + 4#64
      rw [BitVec.add_assoc]
      rfl
    exact (read_put _ _ _).trans (congrArg some next)
  have patchRegs := Libp2p.VarintPut.RISCV64.patchWord_regs m (p.physical (linkSlot sp)) ra
  have preserve (r : Register) (other : r ≠ .PC) :
      b.regs.get? r = m.regs.get? r := by
    change (put (patchWord m (p.physical (linkSlot sp)) ra) .PC _).regs.get? r = _
    rw [read_put_other _ _ _ _ other, patchRegs]
  exact ⟨first, second, frameB, pcB, (preserve .x2 (by decide)).trans spM,
    (preserve .x1 (by decide)).trans raM⟩

end Libp2p.ByteComparison.RISCV64
