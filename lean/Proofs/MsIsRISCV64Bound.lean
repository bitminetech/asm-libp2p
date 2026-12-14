import Requirements.MsIsRISCV64Equal
import Proofs.ByteComparisonRISCV64Trace

namespace Libp2p.MsIs.RISCV64
open Discv5.Baseline
open ByteComparison.RISCV64 (Side sideSites left right Descriptor unequalSites publicTrace)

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

private theorem childBound (c : Call) (small : c.count.toNat ≤ maximumComparedBytes) :
    (childTrace c).length ≤ 1185 := by
  unfold childTrace
  let d := compareDescriptor c
  by_cases same : d.leaf.count = d.rightLength
  · have len := ByteComparison.RISCV64.traceLength (callee c.base) c.job c.left c.right c.out c.job d
    rw [same] at len
    change c.count.toNat ≤ 128 at small
    change d.rightLength.toNat ≤ 128 at small
    exact Nat.le_trans len (by omega)
  · have bound := unequalLength d
    change (publicTrace _ _ _ _ _ _ d).length ≤ _
    simp only [publicTrace, if_neg same, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    omega

theorem traceBound (c : Call) : (trace c).length ≤ 1209 := by
  by_cases small : c.count.toNat ≤ maximumComparedBytes
  · have bound := childBound c small
    simp only [trace, if_pos small, List.length_append, List.length_map, startSites, bodySites,
      endSites, List.length_cons, List.length_nil]
    omega
  · rw [trace, if_neg small]
    decide +kernel

end Libp2p.MsIs.RISCV64
