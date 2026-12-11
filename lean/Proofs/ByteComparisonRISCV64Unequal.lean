import Proofs.ByteComparisonRISCV64Mismatch

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)
open Libp2p.VarintPut.RISCV64 (patchWord)
open ByteEquality.RISCV64 (descriptorWord)

def sideBad (extent offset count : Address) : Prop :=
  extent.toNat < offset.toNat ∨ (extent - offset).toNat < count.toNat

instance (extent offset count : Address) : Decidable (sideBad extent offset count) :=
  inferInstanceAs (Decidable (_ ∨ _))

def unequalSites (d : Descriptor) : List Index :=
  let l := d.leaf
  sideSites left l.leftExtent l.leftOffset ++
    if sideBad l.leftExtent l.leftOffset l.count then [18, 19]
    else sideSites right l.rightExtent l.rightOffset ++
      if sideBad l.rightExtent l.rightOffset d.rightLength then [18, 19] else [15, 16, 17]

private theorem guardDecision {d : Descriptor} :
    d.toJob.Valid ↔
      ¬sideBad d.leaf.leftExtent d.leaf.leftOffset d.leaf.count ∧
      ¬sideBad d.leaf.rightExtent d.leaf.rightOffset d.rightLength := by
  rw [mismatch_guard]
  simp only [sideBad, not_or, and_assoc]

private theorem outPreserved {p : Placement} {writes : List Region} {s t u : Machine}
    (before : Frame p writes s t) (after : Frame p writes s u) :
    u.regs.get? .x13 = t.regs.get? .x13 :=
  (after.stable.registers .x13 rfl).trans (before.stable.registers .x13 rfl).symm

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000
theorem unequalPath {p : Placement} {base job out sp : Address} {s t : Machine} {writes regions : List Region}
    (boundary : Boundary p s base writes) (frame : Frame p writes s t)
    (access : DescriptorAccess p s job) (protectedJob : (⟨job, 48⟩ : Region) ∈ regions) (output : MismatchOutput p s out writes)
    (protectedOut : (⟨out, 8⟩ : Region) ∈ regions)
    (valid : (⟨base, executableExtent⟩ : Region).Valid) (loaded : ImageMapped (p.view s) base)
    (even : base.toNat % 2 = 0) (pc : t.regs.get? .PC = some (sitePC base 5))
    (arg : GPR.descriptor.get t = some job) (ptr : t.regs.get? .x13 = some out)
    (count : GPR.count.get t = some (readJob p t job).leaf.count)
    (rightLength : GPR.destOffset.get t = some (readJob p t job).rightLength) :
    let d := readJob p t job
    ∃ u, LocalPath p base regions (unequalSites d) ((unequalSites d).map (publicEvent base job sp out)) t u ∧ Frame p writes s u ∧
      u.regs.get? .PC = some (sitePC base 21) ∧ u.regs.get? .x2 = t.regs.get? .x2 ∧
      u.regs.get? .x10 = some (if d.toJob.Valid then (0 : Address) else 1) ∧
      u.mem = if d.toJob.Valid then (patchWord t (p.physical out) 0).mem else t.mem := by
  intro d
  obtain ⟨a, pathA, frameA, pcA, memA, argA, _, rightA, spA⟩ :=
    sideGuard (sp := sp) (out := out) leftShape boundary frame access protectedJob valid loaded even pc arg count
  by_cases badLeft : sideBad d.leaf.leftExtent d.leaf.leftOffset d.leaf.count
  · have rejectPC : a.regs.get? .PC = some (sitePC base 18) := by
      change a.regs.get? .PC = some (sitePC base (sideTarget left
        d.leaf.leftExtent d.leaf.leftOffset d.leaf.count)) at pcA
      rw [sideTarget, if_pos (show _ ∨ _ from badLeft)] at pcA
      exact pcA
    obtain ⟨u, tail, final, exitPC, status, mem, spFinal⟩ :=
      statusExit (regions := regions) (job := job) (sp := sp) (out := out) boundary frameA valid loaded even rejectPC rejectShape
    have invalid : ¬d.toJob.Valid := fun good => (guardDecision.mp good).1 badLeft
    refine ⟨u, ?_, final, exitPC, spFinal.trans spA, ?_, ?_⟩
    · rw [unequalSites, if_pos badLeft, List.map_append]
      exact pathA.append tail
    · rwa [if_neg invalid]
    · rw [if_neg invalid]
      exact mem.trans memA
  · have rightPC : a.regs.get? .PC = some (sitePC base 10) := by
      change a.regs.get? .PC = some (sitePC base (sideTarget left
        d.leaf.leftExtent d.leaf.leftOffset d.leaf.count)) at pcA
      rw [sideTarget, if_neg (show ¬(_ ∨ _) from badLeft)] at pcA
      exact pcA
    obtain ⟨b, pathB, frameB, pcB, memB, _, _, _, spB⟩ :=
      sideGuard (sp := sp) (out := out) rightShape boundary frameA access protectedJob valid loaded even rightPC argA (rightA.trans rightLength)
    have memoryToDescriptor (offset : BitVec 12) :
        descriptorWord p a job offset = descriptorWord p t job offset := by
      unfold descriptorWord Placement.view
      rw [memA]
    have mappedExtent : descriptorWord p a job right.extentOffset = d.leaf.rightExtent :=
      memoryToDescriptor _
    have mappedOffset : descriptorWord p a job right.offsetOffset = d.leaf.rightOffset :=
      memoryToDescriptor _
    rw [mappedExtent, mappedOffset] at pathB pcB
    by_cases badRight : sideBad d.leaf.rightExtent d.leaf.rightOffset d.rightLength
    · have rejectPC : b.regs.get? .PC = some (sitePC base 18) := by
        rw [sideTarget, if_pos (show _ ∨ _ from badRight)] at pcB
        exact pcB
      obtain ⟨u, tail, final, exitPC, status, mem, spFinal⟩ :=
        statusExit (regions := regions) (job := job) (sp := sp) (out := out) boundary frameB valid loaded even rejectPC rejectShape
      have invalid : ¬d.toJob.Valid := fun good => (guardDecision.mp good).2 badRight
      refine ⟨u, ?_, final, exitPC, spFinal.trans (spB.trans spA), ?_, ?_⟩
      · rw [unequalSites, if_neg badLeft, if_pos badRight, List.map_append, List.map_append]
        exact pathA.append (pathB.append tail)
      · rwa [if_neg invalid]
      · rw [if_neg invalid]
        exact mem.trans (memB.trans memA)
    · have outputPC : b.regs.get? .PC = some (sitePC base 15) := by
        rw [sideTarget, if_neg (show ¬(_ ∨ _) from badRight)] at pcB
        exact pcB
      obtain ⟨store, frameStore, pcStore, memStore, spStore⟩ :=
        outputZero boundary frameB valid loaded even outputPC output protectedOut ((outPreserved frame frameB).trans ptr)
      obtain ⟨u, tail, final, exitPC, status, mem, spFinal⟩ :=
        statusExit (regions := regions) (job := job) (sp := sp) (out := out) boundary frameStore valid loaded even pcStore successShape
      have good : d.toJob.Valid := guardDecision.mpr ⟨badLeft, badRight⟩
      refine ⟨u, ?_, final, exitPC, spFinal.trans (spStore.trans (spB.trans spA)), ?_, ?_⟩
      · rw [unequalSites, if_neg badLeft, if_neg badRight]
        rw [List.map_append, List.map_append]
        have evt : observation base 15 b = publicEvent base job sp out 15 :=
          outAccess_data ((outPreserved frame frameB).trans ptr)
        have step : LocalPath p base regions [15, 16, 17]
            ([15, 16, 17].map (publicEvent base job sp out)) b u := by
          change LocalPath p base regions [15, 16, 17]
            (publicEvent base job sp out 15 :: ([16, 17].map (publicEvent base job sp out))) b u
          rw [← evt]
          exact .step store tail
        exact pathA.append (pathB.append step)
      · rwa [if_pos good]
      · rw [if_pos good]
        exact mem.trans (memStore.trans
          (Libp2p.VarintPut.RISCV64.patchWord_mem_congr _ _ _ _ (memB.trans memA)))

end Libp2p.ByteComparison.RISCV64
