import Proofs.PeerFindARM64Public

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

theorem public_result (table : Nat) {x y : PeerID} {xs ys : List Entry}
    (q : SameID x y) (recs : SameRecords xs ys) : result table x xs = result table y ys := by
  unfold result
  rw [← search_reference,← search_reference]
  induction xs generalizing table ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons e xs ih =>
    cases ys with
    | nil => contradiction
    | cons f ys =>
      rw [SameRecords] at recs
      have eq : qualifies x e = qualifies y f := by
        by_cases free : e.occupancy = 0#32
        · simp [qualifies,free,recs.1.mp free]
        · have i1 : (e.occupancy != 0#32) = true := by simpa using free
          have i2 : (f.occupancy != 0#32) = true := by simpa using mt recs.1.mpr free
          rw [qualifies,qualifies,i1,i2,(recs.2.1 free).compare q]
      simp only [search,eq]
      split
      · rfl
      · exact ih (table + stride) recs.2.2

#print axioms public_result
end Libp2p.PeerFind.ARM64
