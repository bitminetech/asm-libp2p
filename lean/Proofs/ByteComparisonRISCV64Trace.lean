import Proofs.ByteComparisonRISCV64Schedule

namespace Libp2p.ByteComparison.RISCV64

open Discv5.Baseline
open Libp2p.Copy.RISCV64 (Event)

private theorem repeatLength (base left right : Address) (start n : Nat) :
    (ByteEquality.RISCV64.repeatEvents base left right start n).length = 9 * n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [ByteEquality.RISCV64.repeatEvents, List.length_append, ih]
    change 9 + 9 * n = 9 * (n + 1)
    omega

private theorem replicateLength (n : Nat) :
    (List.replicate n ByteEquality.RISCV64.loopSites).flatten.length = 9 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    change 9 + 9 * n = 9 * (n + 1)
    omega

private theorem leafLength (base job left right out : Address) (d : ByteEquality.RISCV64.Descriptor) :
    (ByteEquality.RISCV64.callEvents base job left right out d).length =
      (ByteEquality.RISCV64.callSites d).length := by
  unfold ByteEquality.RISCV64.callEvents ByteEquality.RISCV64.callSites
  by_cases valid : d.toJob.Valid
  · simp only [if_pos valid, List.length_append, List.length_map, repeatLength, replicateLength,
      ByteEquality.RISCV64.successEvents]
  · simp only [if_neg valid, List.length_append, List.length_map, ByteEquality.RISCV64.rejectEvents]

private theorem sideLength (side : Side) (extent offset : Address) :
    (sideSites side extent offset).length ≤ 5 := by
  unfold sideSites
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem unequalLength (d : Descriptor) : (unequalSites d).length ≤ 13 := by
  dsimp only [unequalSites]
  have one := sideLength left d.leaf.leftExtent d.leaf.leftOffset
  have two := sideLength right d.leaf.rightExtent d.leaf.rightOffset
  split
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

theorem traceLength (base job left right out sp : Address) (d : Descriptor) :
    (publicTrace base job left right out sp d).length ≤ 33 + 9 * d.leaf.count.toNat := by
  by_cases same : d.leaf.count = d.rightLength
  · have bounded := ByteEquality.RISCV64.callLength d.leaf
    simp only [publicTrace, if_pos same, List.length_append, List.length_map, List.length_cons,
      List.length_nil, leafLength]
    omega
  · have bounded := unequalLength d
    simp only [publicTrace, if_neg same, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    omega

end Libp2p.ByteComparison.RISCV64
