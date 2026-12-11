import Proofs.ByteComparisonRISCV64MemoryResult

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR UserRAM Event)
open ByteEquality.RISCV64 (descriptorWord)

def writeRegions (sp out : Address) : List Region := [stackRegion sp, ⟨out, 8⟩]

structure Entry (p : Placement) (base job left right out sp ra : Address) (inputs : List Region)
    (s : Machine) : Prop where
  boundary : Boundary p s base (writeRegions sp out)
  leaf : LeafDomain p base job left right out inputs (writeRegions sp out) s
  image : ImageMapped (p.view s) base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0
  pc : s.regs.get? .PC = some (sitePC base 0)
  outside : ∀ i : Index, sitePC base i ≠ ra
  outsideLeaf : ∀ i : ByteEquality.RISCV64.Index, ByteEquality.RISCV64.sitePC (callee base) i ≠ ra
  returnEven : Sail.BitVec.access ra 0 = 0#1
  stack : s.regs.get? .x2 = some sp
  link : s.regs.get? .x1 = some ra
  jobArgument : GPR.descriptor.get s = some job
  leftArgument : GPR.source.get s = some left
  rightArgument : GPR.dest.get s = some right
  outArgument : s.regs.get? .x13 = some out
  descriptor : DescriptorAccess p s job
  save : StackSave p base sp s (writeRegions sp out)
  result : MismatchOutput p s out (writeRegions sp out)
  stackRead : ∀ t, Stable p s t →
    ReadAt (p.view t) t (linkSlot sp) (p.physical (linkSlot sp)) 8 (.Load .Data)
  stackUnmasked : ∀ t, Stable p s t →
    (transform_effective_address (.Virtaddr (linkSlot sp)) (.Load .Data)).run t =
      .ok (.Virtaddr (linkSlot sp)) t
  stackProfile : ∀ t, Stable p s t → UserRAM t
  privateStack : ∀ a, (stackRegion sp).Contains a →
    ∀ r ∈ inputs, ∀ b, r.Contains b → p.physical a ≠ p.physical b
  privateJob : ∀ a, (stackRegion sp).Contains a → ∀ offset : BitVec 12,
    offset ∈ [0, 8, 16, 24, 32, 40] → ∀ i < 8,
      p.physical a ≠ p.physical (jobAddress job offset + BitVec.ofNat 64 i)
  separateStack : ∀ a, (⟨out, 8⟩ : Region).Contains a → ∀ b,
    (stackRegion sp).Contains b → p.physical a ≠ p.physical b

set_option Elab.async false
set_option maxRecDepth 4000
theorem Entry.savedDescriptor {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s) :
    readJob p (saveLinkState p base sp ra s) job = readJob p s job := by
  have word (offset : BitVec 12) (allowed : offset ∈ [0, 8, 16, 24, 32, 40]) :
      descriptorWord p (saveLinkState p base sp ra s) job offset = descriptorWord p s job offset := by
    unfold descriptorWord
    apply congrArg (extend_value false)
    apply mapped_equal
    intro i hi
    exact saveLink_outside e.save _ (fun a inside => e.privateJob a inside offset allowed i hi)
  simp only [readJob, ByteEquality.RISCV64.readJob,
    word 0 (by decide), word 8 (by decide), word 16 (by decide),
    word 24 (by decide), word 32 (by decide), word 40 (by decide)]

theorem Entry.savedOutcome {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s) :
    outcome p (saveLinkState p base sp ra s) job left right = outcome p s job left right := by
  apply outcome_view e.savedDescriptor
  · intro i hi
    have hi' : i < (ByteEquality.RISCV64.readJob p s job).leftExtent.toNat := by
      simpa only [e.savedDescriptor] using hi
    have span : (⟨left, (ByteEquality.RISCV64.readJob p s job).leftExtent.toNat⟩ : Region).Contains
        (left + BitVec.ofNat 64 i) :=
      Libp2p.VarintLength.RISCV64.region_contains_offset ⟨left, _⟩ e.leaf.leftFits i hi'
    exact saveLink_outside e.save _ (fun a within => e.privateStack a within _ e.leaf.leftRegion _ span)
  · intro i hi
    have hi' : i < (ByteEquality.RISCV64.readJob p s job).rightExtent.toNat := by
      simpa only [e.savedDescriptor] using hi
    have span : (⟨right, (ByteEquality.RISCV64.readJob p s job).rightExtent.toNat⟩ : Region).Contains
        (right + BitVec.ofNat 64 i) :=
      Libp2p.VarintLength.RISCV64.region_contains_offset ⟨right, _⟩ e.leaf.rightFits i hi'
    exact saveLink_outside e.save _ (fun a within => e.privateStack a within _ e.leaf.rightRegion _ span)

theorem Path.prepend {p : Placement} {base job left right out ra : Address}
    {sites : List Index} {events : List Event} {s t u : Machine}
    (outside : ∀ i : Index, sitePC base i ≠ ra) (prefixPath : Path base sites s t)
    (suffixPath : Observed p base job left right out ra events t u) :
    ∃ log, Observed p base job left right out ra (log ++ events) s u := by
  induction prefixPath with
  | done => exact ⟨[], suffixPath⟩
  | @step i is a b c step _ ih =>
    obtain ⟨log, path⟩ := ih suffixPath
    exact ⟨observation base i a :: log, .next (outside i) step path⟩

end Libp2p.ByteComparison.RISCV64
