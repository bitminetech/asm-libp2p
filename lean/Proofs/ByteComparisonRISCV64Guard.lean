import Proofs.ByteComparisonRISCV64Dispatch
import Proofs.ByteComparisonRISCV64LocalPath
import Proofs.ByteComparisonRISCV64Events

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open ByteEquality.RISCV64 (descriptorWord)

def fallthrough (base : Address) (i : Index) (s : Machine) : Machine :=
  put (staged base i s) .PC (sequentialTarget base i)

theorem fallthroughGet (r : GPR) (base : Address) (i : Index) (s : Machine) :
    r.get (fallthrough base i s) = r.get s := by
  rw [fallthrough, GPR.getPC, staged, GPR.getNext]

theorem Frame.fallthrough {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (base : Address) (i : Index) :
    Frame p writes s (fallthrough base i t) :=
  (frame.stage base i).trans (Frame.putLocal p writes _ .PC rfl _)

theorem Frame.redirect {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (base : Address) (i : Index) (target : Address) :
    Frame p writes s (redirect base i target t) :=
  ((frame.stage base i).trans (Frame.putLocal p writes _ .nextPC rfl _)).trans
    (Frame.putLocal p writes _ .PC rfl _)

structure Side where
  extent : Index
  offset : Index
  checkOffset : Index
  subtract : Index
  checkCount : Index
  pass : Index
  extentOffset : BitVec 12
  offsetOffset : BitVec 12
  badOffsetDisp : BitVec 13
  badCountDisp : BitVec 13
  countRegister : GPR

def left : Side := ⟨5, 6, 7, 8, 9, 10, 0, 8, 40, 32, .count⟩
def right : Side := ⟨10, 11, 12, 13, 14, 15, 16, 24, 20, 12, .destOffset⟩

def below (a b : Address) : Prop := a.toNat < b.toNat
instance (a b : Address) : Decidable (below a b) := inferInstanceAs (Decidable (a.toNat < b.toNat))

structure Shape (side : Side) : Prop where
  extent : JobLoad side.extent side.extentOffset .sourceOffset
  offset : JobLoad side.offset side.offsetOffset .mode
  boundOffset : Branch side.checkOffset side.badOffsetDisp (.Regidx 7) (.Regidx 28) 18 below
  subtract : Binary side.subtract (.Regidx 7) (.Regidx 28) (.Regidx 7) (· - ·)
  boundCount : Branch side.checkCount side.badCountDisp (.Regidx 7)
    (.Regidx side.countRegister.index) 18 below
  toOffset : ∀ base, sequentialTarget base side.extent = sitePC base side.offset
  toCheckOffset : ∀ base, sequentialTarget base side.offset = sitePC base side.checkOffset
  toSubtract : ∀ base, sequentialTarget base side.checkOffset = sitePC base side.subtract
  toCheckCount : ∀ base, sequentialTarget base side.subtract = sitePC base side.checkCount
  toPass : ∀ base, sequentialTarget base side.checkCount = sitePC base side.pass
  countNotExtent : side.countRegister ≠ .sourceOffset
  countNotOffset : side.countRegister ≠ .mode
  cleanOffset : side.checkOffset ∈ cleanSites
  cleanSubtract : side.subtract ∈ cleanSites
  cleanCount : side.checkCount ∈ cleanSites

set_option Elab.async false
set_option maxRecDepth 4000
theorem leftShape : Shape left := by
  refine ⟨.leftExtent, .leftOffset, .leftOffset, .leftCapacity, .leftCount, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro base; change base + 16#64 + 4#64 = base + 20#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 20#64 + 4#64 = base + 24#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 24#64 + 4#64 = base + 28#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 28#64 + 4#64 = base + 32#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 32#64 + 4#64 = base + 36#64; rw [BitVec.add_assoc]; rfl
  · decide
  · decide
  · decide
  · decide
  · decide

set_option Elab.async false
set_option maxRecDepth 4000
theorem rightShape : Shape right := by
  refine ⟨.rightExtent, .rightOffset, .rightOffset, .rightCapacity, .rightCount, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro base; change base + 36#64 + 4#64 = base + 40#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 40#64 + 4#64 = base + 44#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 44#64 + 4#64 = base + 48#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 48#64 + 4#64 = base + 52#64; rw [BitVec.add_assoc]; rfl
  · intro base; change base + 52#64 + 4#64 = base + 56#64; rw [BitVec.add_assoc]; rfl
  · decide
  · decide
  · decide
  · decide
  · decide


def sideSites (side : Side) (extent offset : Address) : List Index :=
  [side.extent, side.offset, side.checkOffset] ++
    if extent.toNat < offset.toNat then [] else [side.subtract, side.checkCount]

def sideTarget (side : Side) (extent offset count : Address) : Index :=
  if extent.toNat < offset.toNat ∨ (extent - offset).toNat < count.toNat then 18 else side.pass

set_option maxRecDepth 4000
set_option maxHeartbeats 500000
theorem sideGuard {p : Placement} {base job count sp out : Address} {s t : Machine} {writes regions : List Region}
    {side : Side} (shape : Shape side) (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (access : DescriptorAccess p s job) (protectedJob : (⟨job, 48⟩ : Region) ∈ regions) (valid : (⟨base, executableExtent⟩ : Region).Valid)
    (loaded : ImageMapped (p.view s) base) (even : base.toNat % 2 = 0)
    (pc : t.regs.get? .PC = some (sitePC base side.extent)) (arg : GPR.descriptor.get t = some job)
    (countReg : side.countRegister.get t = some count) :
    let extent := descriptorWord p t job side.extentOffset
    let offset := descriptorWord p t job side.offsetOffset
    ∃ u, LocalPath p base regions (sideSites side extent offset)
      ((sideSites side extent offset).map (publicEvent base job sp out)) t u ∧ Frame p writes s u ∧
      u.regs.get? .PC = some (sitePC base (sideTarget side extent offset count)) ∧
      u.mem = t.mem ∧ GPR.descriptor.get u = some job ∧
      GPR.count.get u = GPR.count.get t ∧ GPR.destOffset.get u = GPR.destOffset.get t ∧
      u.regs.get? .x2 = t.regs.get? .x2 := by
  intro extent offset
  let a := linearState base side.extent t .sourceOffset extent
  let b := linearState base side.offset a .mode offset
  obtain ⟨_, frameA⟩ := descriptorFetch frame access shape.extent
    (frame.codeAt boundary valid loaded even pc) arg
  have one := descriptorLocal (frame.context boundary loaded valid even) boundary access
    shape.extent protectedJob (access.span _ shape.extent.member) pc arg
  have pcA : a.regs.get? .PC = some (sitePC base side.offset) :=
    (linearPC base side.extent t .sourceOffset extent).trans (congrArg some (shape.toOffset base))
  have argA : GPR.descriptor.get a = some job :=
    (linearOther (by decide) base side.extent t extent : GPR.descriptor.get a = GPR.descriptor.get t).trans arg
  obtain ⟨_, frameB⟩ := descriptorFetch frameA access shape.offset
    (frameA.codeAt boundary valid loaded even pcA) argA
  have two := descriptorLocal (frameA.context boundary loaded valid even) boundary access
    shape.offset protectedJob (access.span _ shape.offset.member) pcA argA
  have pcB : b.regs.get? .PC = some (sitePC base side.checkOffset) :=
    (linearPC base side.offset a .mode offset).trans (congrArg some (shape.toCheckOffset base))
  have extentB : GPR.sourceOffset.get b = some extent :=
    (linearOther (by decide) base side.offset a offset :
      GPR.sourceOffset.get b = GPR.sourceOffset.get a).trans (linearGet _ _ _ _ _)
  have offsetB : GPR.mode.get b = some offset := linearGet _ _ _ _ _
  have localOffset := (frameB.context boundary loaded valid even).localBranch boundary pcB
    shape.boundOffset extentB offsetB (regions := regions)

  have unchanged {r : GPR} (neExtent : r ≠ .sourceOffset) (neOffset : r ≠ .mode) :
      r.get b = r.get t :=
    (linearOther neOffset base side.offset a offset).trans
      (linearOther neExtent base side.extent t extent)
  have spareLinear (i : Index) (state : Machine) (r : GPR) (v : Address)
      (different : (.x2 : Register) ≠ r.reg) :
      (linearState base i state r v).regs.get? .x2 = state.regs.get? .x2 :=
    (read_put_other _ .PC .x2 _ (by decide)).trans
      ((read_put_other _ r.reg .x2 _ different).trans (read_put_other _ .nextPC .x2 _ (by decide)))
  have spareRedirect (i : Index) (target : Address) (state : Machine) :
      (redirect base i target state).regs.get? .x2 = state.regs.get? .x2 :=
    (read_put_other _ .PC .x2 _ (by decide)).trans
      ((read_put_other _ .nextPC .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide)))
  have spareFallthrough (i : Index) (state : Machine) :
      (fallthrough base i state).regs.get? .x2 = state.regs.get? .x2 :=
    (read_put_other _ .PC .x2 _ (by decide)).trans (read_put_other _ .nextPC .x2 _ (by decide))
  have spB : b.regs.get? .x2 = t.regs.get? .x2 :=
    (spareLinear _ a .mode offset (by decide)).trans (spareLinear _ t .sourceOffset extent (by decide))
  have event1 : observation base side.extent t = publicEvent base job sp out side.extent :=
    jobAccess_data shape.extent arg
  have event2 : observation base side.offset a = publicEvent base job sp out side.offset :=
    jobAccess_data shape.offset argA
  have event3 : observation base side.checkOffset b = publicEvent base job sp out side.checkOffset :=
    cleanAccess shape.cleanOffset
  by_cases gap : extent.toNat < offset.toNat
  · let u := redirect base side.checkOffset (sitePC base 18) b
    have three : LocalAt p base regions side.checkOffset b u := by
      have taken : below extent offset := gap
      simpa only [testState, decide_eq_true taken, if_true] using localOffset
    have same (r : GPR) : r.get u = r.get b := by
      simp only [u, redirect, staged, GPR.getPC, GPR.getNext]
    refine ⟨u, ?_, frameB.redirect _ _ _, ?_, rfl,
      (same _).trans ((unchanged (by decide) (by decide)).trans arg),
      (same _).trans (unchanged (by decide) (by decide)),
      (same _).trans (unchanged (by decide) (by decide)), (spareRedirect _ _ _).trans spB⟩
    · rw [sideSites, if_pos gap]
      simp only [List.append_nil, List.map_cons, List.map_nil, ← event1, ← event2, ← event3]
      exact .step one (.step two (.step three (.done u)))
    · simp only [sideTarget, if_pos (Or.inl gap)]
      exact read_put _ _ _
  · let c := fallthrough base side.checkOffset b
    let d := linearState base side.subtract c .sourceOffset (extent - offset)
    have three : LocalAt p base regions side.checkOffset b c := by
      have passed : ¬below extent offset := gap
      simpa only [testState, decide_eq_false passed, Bool.false_eq_true, if_false] using localOffset
    have frameC := frameB.fallthrough base side.checkOffset
    have pcC : c.regs.get? .PC = some (sitePC base side.subtract) :=
      (read_put _ _ _).trans (congrArg some (shape.toSubtract base))
    have leftC : GPR.sourceOffset.get c = some extent := (fallthroughGet _ _ _ _).trans extentB
    have rightC : GPR.mode.get c = some offset := (fallthroughGet _ _ _ _).trans offsetB
    have four : LocalAt p base regions side.subtract c d :=
      (frameC.context boundary loaded valid even).localBinary boundary pcC (left := .sourceOffset) (right := .mode) shape.subtract leftC rightC
    have frameD : Frame p writes s d :=
      (((frameC.stage base side.subtract).trans (Frame.putLocal p writes _ .x7 rfl _)).trans
        (Frame.putLocal p writes _ .PC rfl _))
    have pcD : d.regs.get? .PC = some (sitePC base side.checkCount) :=
      (linearPC _ _ _ _ _).trans (congrArg some (shape.toCheckCount base))
    have common {r : GPR} (neExtent : r ≠ .sourceOffset) (neOffset : r ≠ .mode) :
        r.get d = r.get t :=
      (linearOther neExtent base side.subtract c (extent - offset)).trans
        ((fallthroughGet _ _ _ _).trans (unchanged neExtent neOffset))
    have qtyD : side.countRegister.get d = some count :=
      (common shape.countNotExtent shape.countNotOffset).trans countReg
    have capacityD : GPR.sourceOffset.get d = some (extent - offset) := linearGet _ _ _ _ _
    have spD : d.regs.get? .x2 = t.regs.get? .x2 :=
      (spareLinear _ c .sourceOffset _ (by decide)).trans ((spareFallthrough _ b).trans spB)
    have last := (frameD.context boundary loaded valid even).localBranch boundary pcD
      shape.boundCount capacityD qtyD (regions := regions)
    have event4 : observation base side.subtract c = publicEvent base job sp out side.subtract :=
      cleanAccess shape.cleanSubtract
    have event5 : observation base side.checkCount d = publicEvent base job sp out side.checkCount :=
      cleanAccess shape.cleanCount
    by_cases short : (extent - offset).toNat < count.toNat
    · let u := redirect base side.checkCount (sitePC base 18) d
      have five : LocalAt p base regions side.checkCount d u := by
        have taken : below (extent - offset) count := short
        simpa only [testState, decide_eq_true taken, if_true] using last
      have same (r : GPR) : r.get u = r.get d := by
        simp only [u, redirect, staged, GPR.getPC, GPR.getNext]
      refine ⟨u, ?_, frameD.redirect _ _ _, ?_, rfl,
        (same _).trans ((common (by decide) (by decide)).trans arg),
        (same _).trans (common (by decide) (by decide)),
        (same _).trans (common (by decide) (by decide)), (spareRedirect _ _ _).trans spD⟩
      · rw [sideSites, if_neg gap]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          ← event1, ← event2, ← event3, ← event4, ← event5]
        exact .step one (.step two (.step three (.step four (.step five (.done u)))))
      · simp only [sideTarget, if_pos (Or.inr short)]
        exact read_put _ _ _
    · let u := fallthrough base side.checkCount d
      have five : LocalAt p base regions side.checkCount d u := by
        have passed : ¬below (extent - offset) count := short
        simpa only [testState, decide_eq_false passed, Bool.false_eq_true, if_false] using last
      refine ⟨u, ?_, frameD.fallthrough _ _, ?_, rfl,
        (fallthroughGet _ _ _ _).trans ((common (by decide) (by decide)).trans arg),
        (fallthroughGet _ _ _ _).trans (common (by decide) (by decide)),
        (fallthroughGet _ _ _ _).trans (common (by decide) (by decide)), (spareFallthrough _ _).trans spD⟩
      · rw [sideSites, if_neg gap]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          ← event1, ← event2, ← event3, ← event4, ← event5]
        exact .step one (.step two (.step three (.step four (.step five (.done u)))))
      · rw [sideTarget, if_neg (fun h => h.elim gap short)]
        exact (read_put _ _ _).trans (congrArg some (shape.toPass base))

end Libp2p.ByteComparison.RISCV64

