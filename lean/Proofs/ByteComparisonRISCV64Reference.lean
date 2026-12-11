import Proofs.ByteComparisonRISCV64Linked
import Proofs.ByteComparison

namespace Libp2p.ByteComparison.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ByteEquality.RISCV64 (descriptorWord snapshot snapshot_size)

structure Descriptor where
  leaf : ByteEquality.RISCV64.Descriptor
  rightLength : Address
  deriving DecidableEq

def readJob (p : Placement) (s : Machine) (job : Address) : Descriptor :=
  ⟨ByteEquality.RISCV64.readJob p s job, descriptorWord p s job 40⟩

def Descriptor.toJob (d : Descriptor) : Job := ⟨d.leaf.toJob, d.rightLength.toNat⟩

def outcomeOf (p : Placement) (s : Machine) (left right : Address) (d : Descriptor) : Option Bool :=
  evaluate d.toJob (snapshot p s left d.leaf.leftExtent.toNat)
    (snapshot p s right d.leaf.rightExtent.toNat)
    (snapshot_size p s left _) (snapshot_size p s right _)

def outcome (p : Placement) (s : Machine) (job left right : Address) : Option Bool :=
  outcomeOf p s left right (readJob p s job)

theorem outcome_matching {p : Placement} {s : Machine} {job left right : Address}
    (matched : (readJob p s job).leaf.count = (readJob p s job).rightLength) :
    outcome p s job left right = ByteEquality.RISCV64.outcome p s job left right := by
  unfold outcome outcomeOf ByteEquality.RISCV64.outcome ByteEquality.RISCV64.outcomeOf
  apply evaluate_equal_lengths
  exact congrArg BitVec.toNat matched

theorem outcome_mismatch {p : Placement} {s : Machine} {job left right : Address}
    (different : (readJob p s job).leaf.count ≠ (readJob p s job).rightLength) :
    outcome p s job left right = if (readJob p s job).toJob.Valid then some false else none := by
  unfold outcome outcomeOf
  apply evaluate_different_lengths
  intro equal
  exact different (BitVec.eq_of_toNat_eq equal)

theorem mismatch_guard {d : Descriptor} :
    d.toJob.Valid ↔
      ¬(d.leaf.leftExtent.toNat < d.leaf.leftOffset.toNat) ∧
      ¬((d.leaf.leftExtent - d.leaf.leftOffset).toNat < d.leaf.count.toNat) ∧
      ¬(d.leaf.rightExtent.toNat < d.leaf.rightOffset.toNat) ∧
      ¬((d.leaf.rightExtent - d.leaf.rightOffset).toNat < d.rightLength.toNat) := by
  rw [valid_iff_subtract]
  simp only [Descriptor.toJob, ByteEquality.RISCV64.Descriptor.toJob]
  by_cases left : d.leaf.leftOffset.toNat ≤ d.leaf.leftExtent.toNat
  · by_cases right : d.leaf.rightOffset.toNat ≤ d.leaf.rightExtent.toNat
    · rw [BitVec.toNat_sub_of_le left, BitVec.toNat_sub_of_le right]
      omega
    · omega
  · omega

#print axioms outcome_matching
#print axioms mismatch_guard

end Libp2p.ByteComparison.RISCV64
