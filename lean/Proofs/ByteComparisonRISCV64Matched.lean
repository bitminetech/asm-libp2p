import Proofs.ByteComparisonRISCV64Dispatch
import Proofs.ByteComparisonRISCV64Saved

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open ByteEquality.RISCV64 (descriptorWord)

def callState (base : Address) (t : Machine) : Machine :=
  put (put (put (staged base 20 t) .nextPC (callee base)) .x1
    (sequentialTarget base 20)) .PC (callee base)

structure LeafDomain (p : Placement) (base job left right out : Address)
    (inputs writes : List Region) (initial : Machine) : Prop where
  grants : ∀ t, Stable p initial t → ByteEquality.RISCV64.Boundary p t (callee base) inputs ⟨out, 8⟩
  valid : (⟨callee base, ByteEquality.RISCV64.executableExtent⟩ : Region).Valid
  image : ByteEquality.RISCV64.ImageMapped (p.view initial) (callee base)
  separateCode : ∀ r ∈ writes, ∀ a, r.Contains a → ∀ i, i < ByteEquality.RISCV64.image.length →
    p.physical a ≠ p.physical (callee base + BitVec.ofNat 64 i)
  jobRegion : (⟨job, 40⟩ : Region) ∈ inputs
  leftRegion : (⟨left, (ByteEquality.RISCV64.readJob p initial job).leftExtent.toNat⟩ : Region) ∈ inputs
  rightRegion : (⟨right, (ByteEquality.RISCV64.readJob p initial job).rightExtent.toNat⟩ : Region) ∈ inputs
  jobFits : job.toNat + 40 ≤ 2 ^ 64
  leftFits : left.toNat + (ByteEquality.RISCV64.readJob p initial job).leftExtent.toNat ≤ 2 ^ 64
  rightFits : right.toNat + (ByteEquality.RISCV64.readJob p initial job).rightExtent.toNat ≤ 2 ^ 64
  outputFits : out.toNat + 8 ≤ 2 ^ 64
  jobAligned : job.toNat % 8 = 0
  leftAligned : left.toNat % 8 = 0
  rightAligned : right.toNat % 8 = 0
  outputAligned : out.toNat % 8 = 0
  separateOutput : ∀ a, (⟨out, 8⟩ : Region).Contains a →
    ∀ r ∈ inputs, ∀ b, r.Contains b → p.physical a ≠ p.physical b
  returnOutside : ∀ i : ByteEquality.RISCV64.Index,
    ByteEquality.RISCV64.sitePC (callee base) i ≠ sequentialTarget base 20

set_option Elab.async false
set_option maxRecDepth 4000
theorem matchedCall {p : Placement} {base job left right out sp : Address}
    {inputs writes regions : List Region} {s t : Machine}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (leaf : LeafDomain p base job left right out inputs writes s)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base 20))
    (arg : GPR.descriptor.get t = some job) (lArg : GPR.source.get t = some left)
    (rArg : GPR.dest.get t = some right) (oArg : t.regs.get? .x13 = some out)
    (spArg : t.regs.get? .x2 = some sp) (output : (⟨out, 8⟩ : Region) ∈ writes)
    (descriptor : ByteEquality.RISCV64.readJob p t job = ByteEquality.RISCV64.readJob p s job) :
    let a := callState base t
    ∃ u, LocalAt p base regions 20 t a ∧
      ByteEquality.RISCV64.Serial p (callee base) job left right out (sequentialTarget base 20) a u ∧
      ByteEquality.RISCV64.Result p job left right out a u ∧
      Frame p writes s u ∧ u.regs.get? .PC = some (sitePC base 21) ∧ u.regs.get? .x2 = some sp ∧
      ByteEquality.RISCV64.Frame p ⟨out, 8⟩ a u ∧
      ((ByteEquality.RISCV64.outcome p a job left right).isSome = true → ByteEquality.RISCV64.Cleared u) ∧
      ByteEquality.RISCV64.ClosedRun p (callee base) (sequentialTarget base 20) inputs ⟨out, 8⟩
        (ByteEquality.RISCV64.callSites (ByteEquality.RISCV64.readJob p a job))
        (ByteEquality.RISCV64.callEvents (callee base) job left right out (ByteEquality.RISCV64.readJob p a job))
        a u ∧
      ByteEquality.RISCV64.Entry p (callee base) job left right out (sequentialTarget base 20) inputs a := by
  intro a
  have shift : callee base = base + BitVec.ofNat 64 (2 ^ 64 - 112) := by
    rw [callee, BitVec.sub_eq_add_neg]
    rfl
  have leafAligned : (callee base).toNat % 2 = 0 := by
    rw [shift, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
    have normalized : (BitVec.ofNat 64 (2 ^ 64 - 112)).toNat % 2 = 0 := by decide
    rw [Nat.add_mod, even, normalized]
  have leafEven : Sail.BitVec.access (callee base) 0 = 0#1 := by
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (Libp2p.VarintLength.RISCV64.aligned_offset (callee base) leafAligned 0 (by decide))
  have returnEven : Sail.BitVec.access (sequentialTarget base 20) 0 = 0#1 := by
    have step : sequentialTarget base 20 = sitePC base 21 := by
      change base + 68#64 + 4#64 = base + 72#64
      rw [BitVec.add_assoc]
      rfl
    rw [step]
    exact sitePC_even even 21
  have stagedFrame := frame.stage base 20
  have first : LocalAt p base regions 20 t a :=
    (frame.context boundary loaded valid even).localCall boundary pc leafEven
  have frameA : Frame p writes s a :=
    (((stagedFrame.trans (Frame.putLocal p writes _ .nextPC rfl _)).trans
      (Frame.putLocal p writes _ .x1 rfl _)).trans (Frame.putLocal p writes _ .PC rfl _))
  have atLeaf : a.regs.get? .PC = some (ByteEquality.RISCV64.sitePC (callee base) 0) := by
    have firstLeaf : ByteEquality.RISCV64.sitePC (callee base) 0 = callee base := BitVec.add_zero _
    rw [firstLeaf]
    exact read_put _ _ _
  have link : a.regs.get? .x1 = some (sequentialTarget base 20) :=
    (read_put_other _ .PC .x1 _ (by decide)).trans (read_put _ _ _)
  have keepReg (r : Register) (otherPC : r ≠ .PC) (otherNext : r ≠ .nextPC) (otherRA : r ≠ .x1) :
      a.regs.get? r = t.regs.get? r :=
    (read_put_other _ .PC r _ otherPC).trans ((read_put_other _ .x1 r _ otherRA).trans
      ((read_put_other _ .nextPC r _ otherNext).trans (read_put_other _ .nextPC r _ otherNext)))
  have leafImage : ByteEquality.RISCV64.ImageMapped (p.view a) (callee base) := by
    intro i hi
    rw [frameA.view_outside _ (fun r member b included => leaf.separateCode r member b included i hi)]
    exact leaf.image i hi
  have readSame : ByteEquality.RISCV64.readJob p a job = ByteEquality.RISCV64.readJob p s job :=
    (show ByteEquality.RISCV64.readJob p a job = ByteEquality.RISCV64.readJob p t job from rfl).trans descriptor
  have entry : ByteEquality.RISCV64.Entry p (callee base) job left right out (sequentialTarget base 20) inputs a :=
    { boundary := leaf.grants a frameA.stable
      code := ⟨leaf.valid, leafImage, leafAligned⟩
      pc := atLeaf
      jobArgument := (keepReg .x10 (by decide) (by decide) (by decide)).trans arg
      leftArgument := (keepReg .x11 (by decide) (by decide) (by decide)).trans lArg
      rightArgument := (keepReg .x12 (by decide) (by decide) (by decide)).trans rArg
      outputArgument := (keepReg .x13 (by decide) (by decide) (by decide)).trans oArg
      jobRegion := leaf.jobRegion
      leftRegion := by rw [readSame]; exact leaf.leftRegion
      rightRegion := by rw [readSame]; exact leaf.rightRegion
      jobFits := leaf.jobFits
      leftFits := by rw [readSame]; exact leaf.leftFits
      rightFits := by rw [readSame]; exact leaf.rightFits
      outputFits := leaf.outputFits
      jobAligned := leaf.jobAligned
      leftAligned := leaf.leftAligned
      rightAligned := leaf.rightAligned
      outputAligned := leaf.outputAligned
      separateOutput := leaf.separateOutput
      link := link
      even := returnEven
      outside := leaf.returnOutside }
  obtain ⟨u, run, abi, leafFrame, result, clear, closed⟩ := verifiedLeaf entry
  have next : sequentialTarget base 20 = sitePC base 21 := by
    change base + 68#64 + 4#64 = base + 72#64
    rw [BitVec.add_assoc]
    rfl
  exact ⟨u, first, run, result, frameA.trans (Frame.leaf output leafFrame),
    abi.1.trans (congrArg some next),
    (abi.2.registers .x2 rfl).trans ((keepReg .x2 (by decide) (by decide) (by decide)).trans spArg),
    leafFrame, clear, closed, entry⟩

end Libp2p.ByteComparison.RISCV64
