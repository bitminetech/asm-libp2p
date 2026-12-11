import Proofs.ByteComparisonARM64Compose

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event x5 x6 x7)
open Discv5.Baseline (Region)
open Libp2p.MplexHeader (Disjoint Span subspan)
open Libp2p.MplexHeader.ARM64.Memory (Agree)

def job (s : State) : Job :=
  ⟨(Libp2p.ByteEquality.ARM64.descriptor s).toJob, (rightLength s).toNat⟩

def outcome (s : State) : Option Bool :=
  let left := Libp2p.ByteEquality.ARM64.leftRegion s
  let right := Libp2p.ByteEquality.ARM64.rightRegion s
  evaluate (job s) (Libp2p.ByteEquality.ARM64.snapshot s.mem left)
    (Libp2p.ByteEquality.ARM64.snapshot s.mem right)
    (Libp2p.ByteEquality.ARM64.snapshot_size _ _) (Libp2p.ByteEquality.ARM64.snapshot_size _ _)

def outputMemory (s : State) (result : Option Bool) : Memory :=
  match result with
  | none => frameMemory s
  | some equal => (frameMemory s).write64 (s.readReg64 .x3) (Libp2p.ByteEquality.ARM64.resultValue equal)

def statusWord (result : Option Bool) : Address := if result.isSome then 0 else 1

private theorem snapshot_agrees {m n : Memory} {region : Region}
    (agree : Agree m n region.base region.size) :
    Libp2p.ByteEquality.ARM64.snapshot m region = Libp2p.ByteEquality.ARM64.snapshot n region := by
  unfold Libp2p.ByteEquality.ARM64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i im in'
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have fit : i < region.size := by simpa using im
    change UInt8.ofBitVec (m.read8 (region.base + BitVec.ofNat 64 i)) = _
    rw [agree.atByte ⟨i, fit⟩]
    rfl

private def evalInMemory
    (desc : Libp2p.ByteEquality.ARM64.Descriptor) (m : Memory) (l r : Address) : Option Bool :=
  ByteEquality.evaluate desc.toJob
    (Libp2p.ByteEquality.ARM64.snapshot m ⟨l, desc.leftExtent.toNat⟩)
    (Libp2p.ByteEquality.ARM64.snapshot m ⟨r, desc.rightExtent.toNat⟩)
    (Libp2p.ByteEquality.ARM64.snapshot_size _ _) (Libp2p.ByteEquality.ARM64.snapshot_size _ _)

private theorem eval_congr (j : ByteEquality.Job) (l₁ l₂ r₁ r₂ : ByteArray)
    (eqL : l₁ = l₂) (eqR : r₁ = r₂) (sL₁ : l₁.size = j.leftExtent) (sL₂ : l₂.size = j.leftExtent)
    (sR₁ : r₁.size = j.rightExtent) (sR₂ : r₂.size = j.rightExtent) :
    ByteEquality.evaluate j l₁ r₁ sL₁ sR₁ = ByteEquality.evaluate j l₂ r₂ sL₂ sR₂ := by
  cases eqL
  cases eqR
  rfl

theorem equal_reference {base : Address} {s : State} (entry : Entry base s)
    (matching : leftLength s = rightLength s) :
    Libp2p.ByteEquality.ARM64.outcome (atLeaf base s) = outcome s := by
  have a1 := atLeaf_arg base s (arg := .x1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have a2 := atLeaf_arg base s (arg := .x2) (by decide) (by decide) (by decide) (by decide) (by decide)
  have desc := atLeaf_descriptor entry
  have leftBytes := snapshot_agrees (frame_preserves entry.frameApartLeft)
  have rightBytes := snapshot_agrees (frame_preserves entry.frameApartRight)
  have sameLength : (job s).count = (job s).rightLength := congrArg BitVec.toNat matching
  have rhs : outcome s = Libp2p.ByteEquality.ARM64.outcome s := by
    unfold outcome
    dsimp only
    exact evaluate_equal_lengths _ _ _ _ _ sameLength
  rw [rhs]
  change evalInMemory (Libp2p.ByteEquality.ARM64.descriptor (atLeaf base s)) (atLeaf base s).mem
      ((atLeaf base s).readReg64 .x1) ((atLeaf base s).readReg64 .x2) =
    evalInMemory (Libp2p.ByteEquality.ARM64.descriptor s) s.mem (s.readReg64 .x1) (s.readReg64 .x2)
  rw [desc, atLeaf_mem, a1, a2]
  exact eval_congr _ _ _ _ _ leftBytes rightBytes _ _ _ _

theorem ready_value_regs {base : Address} {s : State} (entry : Entry base s) :
    (ready base s).readReg64 .x4 = leftLength s ∧
      (ready base s).readReg64 x5 = rightLength s := by
  have values := compare_lengths entry
  unfold ready afterLengths
  exact ⟨values.1, values.2⟩

theorem readiness_valid_iff {base : Address} {s : State} (entry : Entry base s) :
    boundsValid (ready base s) ↔ (job s).Valid := by
  have arg := ready_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide)
  have values := ready_value_regs entry
  have extentL : BoundsSide.left.extent (ready base s) = s.mem.read64 (s.readReg64 .x0) := by
    unfold BoundsSide.extent
    rw [arg, ready_mem]
    change (frameMemory s).read64 (s.readReg64 .x0 + 0#64) = _
    simpa only [BitVec.add_zero] using read_job_words entry 0 (by decide)
  have offsetL : BoundsSide.left.start (ready base s) = s.mem.read64 (s.readReg64 .x0 + 8#64) := by
    unfold BoundsSide.start
    rw [arg, ready_mem]
    change (frameMemory s).read64 (s.readReg64 .x0 + 0#64 + 8#64) = _
    simpa only [BitVec.add_zero] using read_job_words entry 8 (by decide)
  have extentR : BoundsSide.right.extent (ready base s) = s.mem.read64 (s.readReg64 .x0 + 16#64) := by
    unfold BoundsSide.extent
    rw [arg, ready_mem]
    exact read_job_words entry 16 (by decide)
  have offsetR : BoundsSide.right.start (ready base s) = s.mem.read64 (s.readReg64 .x0 + 24#64) := by
    unfold BoundsSide.start
    rw [arg, ready_mem]
    change (frameMemory s).read64 (s.readReg64 .x0 + 16#64 + 8#64) = _
    simpa only [BitVec.add_assoc] using read_job_words entry 24 (by decide)
  simp only [boundsValid, BoundsSide.fails, BoundsSide.bad_iff, BoundsSide.length,
    BoundsSide.lengthReg, extentL, offsetL, extentR, offsetR, values.1, values.2]
  change (¬_ < _ ∧ ¬_ < _) ↔ ((s.mem.read64 (s.readReg64 .x0 + 8#64)).toNat +
      (leftLength s).toNat ≤ (s.mem.read64 (s.readReg64 .x0)).toNat ∧
      (s.mem.read64 (s.readReg64 .x0 + 24#64)).toNat +
      (rightLength s).toNat ≤ (s.mem.read64 (s.readReg64 .x0 + 16#64)).toNat)
  omega

theorem mismatch_reference {base : Address} {s : State} (entry : Entry base s)
    (mismatch : leftLength s ≠ rightLength s) :
    outcome s = if boundsValid (ready base s) then some false else none := by
  unfold outcome
  have lengths : (job s).count ≠ (job s).rightLength :=
    fun e => mismatch (BitVec.eq_of_toNat_eq e)
  rw [evaluate_different_lengths _ _ _ _ _ lengths]
  by_cases valid : boundsValid (ready base s)
  · simp [valid, (readiness_valid_iff entry).mp valid]
  · have invalid : ¬(job s).Valid := fun e => valid ((readiness_valid_iff entry).mpr e)
    simp [valid, invalid]

end Libp2p.ByteComparison.ARM64
