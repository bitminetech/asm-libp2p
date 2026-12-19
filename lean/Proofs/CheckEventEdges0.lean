import Proofs.CheckEventRoute

namespace Libp2p.CheckEvent
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem edge0T (q : Input) (test : q.extent < 16#64) :
    Edge q (.g0) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.extent < 16#64 then .bad else .g2 : Gate) = _
  exact if_pos test

theorem edge0F (q : Input) (test : ¬ (q.extent < 16#64)) :
    Edge q (.g0) (.g2) := by
  refine ⟨trivial, ?_⟩
  change (if q.extent < 16#64 then .bad else .g2 : Gate) = _
  exact if_neg test

theorem edge2T (q : Input) (safety : 8 ≤ q.extent.toNat) (test : q.extent < q.event 0) :
    Edge q (.g2) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.extent < q.event 0 then .bad else .g4 : Gate) = _
  exact if_pos test

theorem edge2F (q : Input) (safety : 8 ≤ q.extent.toNat) (test : ¬ (q.extent < q.event 0)) :
    Edge q (.g2) (.g4) := by
  refine ⟨safety, ?_⟩
  change (if q.extent < q.event 0 then .bad else .g4 : Gate) = _
  exact if_neg test

theorem edge4T (q : Input) (test : q.event 0 < 24#64) :
    Edge q (.g4) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 24#64 then .bad else .g5 : Gate) = _
  exact if_pos test

theorem edge4F (q : Input) (test : ¬ (q.event 0 < 24#64)) :
    Edge q (.g4) (.g5) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 24#64 then .bad else .g5 : Gate) = _
  exact if_neg test

theorem edge5T (q : Input) (test : (q.event 0 &&& 7#64) ≠ 0#64) :
    Edge q (.g5) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 &&& 7#64) ≠ 0#64 then .bad else .g7 : Gate) = _
  exact if_pos test

theorem edge5F (q : Input) (test : ¬ ((q.event 0 &&& 7#64) ≠ 0#64)) :
    Edge q (.g5) (.g7) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 &&& 7#64) ≠ 0#64 then .bad else .g7 : Gate) = _
  exact if_neg test

theorem edge7 (q : Input) (safety : 16 ≤ q.extent.toNat) :
    Edge q (.g7) (.g9) := by
  refine ⟨safety, ?_⟩
  rfl

theorem edge9T (q : Input) (test : q.event 8 ≠ 1#64) :
    Edge q (.g9) (.g13) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 1#64 then .g13 else .g10 : Gate) = _
  exact if_pos test

theorem edge9F (q : Input) (test : ¬ (q.event 8 ≠ 1#64)) :
    Edge q (.g9) (.g10) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 1#64 then .g13 else .g10 : Gate) = _
  exact if_neg test

theorem edge10T (q : Input) (test : q.event 0 < 56#64) :
    Edge q (.g10) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 56#64 then .bad else .g11 : Gate) = _
  exact if_pos test

theorem edge10F (q : Input) (test : ¬ (q.event 0 < 56#64)) :
    Edge q (.g10) (.g11) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 56#64 then .bad else .g11 : Gate) = _
  exact if_neg test

theorem edge11 (q : Input) :
    Edge q (.g11) (.address) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge13T (q : Input) (test : q.event 8 ≠ 2#64) :
    Edge q (.g13) (.g16) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 2#64 then .g16 else .g14 : Gate) = _
  exact if_pos test

theorem edge13F (q : Input) (test : ¬ (q.event 8 ≠ 2#64)) :
    Edge q (.g13) (.g14) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 2#64 then .g16 else .g14 : Gate) = _
  exact if_neg test

theorem edge14 (q : Input) :
    Edge q (.g14) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge16T (q : Input) (test : q.event 8 ≠ 3#64) :
    Edge q (.g16) (.g20) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 3#64 then .g20 else .g17 : Gate) = _
  exact if_pos test

theorem edge16F (q : Input) (test : ¬ (q.event 8 ≠ 3#64)) :
    Edge q (.g16) (.g17) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 3#64 then .g20 else .g17 : Gate) = _
  exact if_neg test

theorem edge17T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g17) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g18 : Gate) = _
  exact if_pos test

theorem edge17F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g17) (.g18) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g18 : Gate) = _
  exact if_neg test

theorem edge18 (q : Input) :
    Edge q (.g18) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge20T (q : Input) (test : q.event 8 ≠ 4#64) :
    Edge q (.g20) (.g28) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 4#64 then .g28 else .g21 : Gate) = _
  exact if_pos test

theorem edge20F (q : Input) (test : ¬ (q.event 8 ≠ 4#64)) :
    Edge q (.g20) (.g21) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 4#64 then .g28 else .g21 : Gate) = _
  exact if_neg test

theorem edge21T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g21) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g22 : Gate) = _
  exact if_pos test

theorem edge21F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g21) (.g22) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g22 : Gate) = _
  exact if_neg test

theorem edge22T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 ≥ 65537#64) :
    Edge q (.g22) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 ≥ 65537#64 then .bad else .g24 : Gate) = _
  exact if_pos test

theorem edge22F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 ≥ 65537#64)) :
    Edge q (.g22) (.g24) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 ≥ 65537#64 then .bad else .g24 : Gate) = _
  exact if_neg test

theorem edge24T (q : Input) (test : (q.event 0 - 32#64) < q.event 24) :
    Edge q (.g24) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g26 : Gate) = _
  exact if_pos test

theorem edge24F (q : Input) (test : ¬ ((q.event 0 - 32#64) < q.event 24)) :
    Edge q (.g24) (.g26) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g26 : Gate) = _
  exact if_neg test

theorem edge26 (q : Input) :
    Edge q (.g26) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge28T (q : Input) (test : q.event 8 ≠ 5#64) :
    Edge q (.g28) (.g32) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 5#64 then .g32 else .g29 : Gate) = _
  exact if_pos test

theorem edge28F (q : Input) (test : ¬ (q.event 8 ≠ 5#64)) :
    Edge q (.g28) (.g29) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 5#64 then .g32 else .g29 : Gate) = _
  exact if_neg test

theorem edge29T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g29) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g30 : Gate) = _
  exact if_pos test

theorem edge29F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g29) (.g30) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g30 : Gate) = _
  exact if_neg test

theorem edge30 (q : Input) :
    Edge q (.g30) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge32T (q : Input) (test : q.event 8 ≠ 6#64) :
    Edge q (.g32) (.g36) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 6#64 then .g36 else .g33 : Gate) = _
  exact if_pos test

theorem edge32F (q : Input) (test : ¬ (q.event 8 ≠ 6#64)) :
    Edge q (.g32) (.g33) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 6#64 then .g36 else .g33 : Gate) = _
  exact if_neg test

theorem edge33T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g33) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g34 : Gate) = _
  exact if_pos test

theorem edge33F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g33) (.g34) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g34 : Gate) = _
  exact if_neg test

theorem edge34 (q : Input) :
    Edge q (.g34) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge36T (q : Input) (test : q.event 8 ≠ 7#64) :
    Edge q (.g36) (.g48) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 7#64 then .g48 else .g37 : Gate) = _
  exact if_pos test

theorem edge36F (q : Input) (test : ¬ (q.event 8 ≠ 7#64)) :
    Edge q (.g36) (.g37) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 7#64 then .g48 else .g37 : Gate) = _
  exact if_neg test

theorem edge37T (q : Input) (test : q.event 0 < 128#64) :
    Edge q (.g37) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 128#64 then .bad else .g38 : Gate) = _
  exact if_pos test

theorem edge37F (q : Input) (test : ¬ (q.event 0 < 128#64)) :
    Edge q (.g37) (.g38) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 128#64 then .bad else .g38 : Gate) = _
  exact if_neg test

theorem edge38T (q : Input) (safety : 64 ≤ q.extent.toNat) (test : q.event 56 ≥ 49#64) :
    Edge q (.g38) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 ≥ 49#64 then .bad else .g40 : Gate) = _
  exact if_pos test

theorem edge38F (q : Input) (safety : 64 ≤ q.extent.toNat) (test : ¬ (q.event 56 ≥ 49#64)) :
    Edge q (.g38) (.g40) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 ≥ 49#64 then .bad else .g40 : Gate) = _
  exact if_neg test

end Libp2p.CheckEvent
