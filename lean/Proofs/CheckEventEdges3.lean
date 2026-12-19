import Proofs.CheckEventRoute

namespace Libp2p.CheckEvent
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem edge132T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 < 1#64) :
    Edge q (.g132) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g134 : Gate) = _
  exact if_pos test

theorem edge132F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 < 1#64)) :
    Edge q (.g132) (.g134) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g134 : Gate) = _
  exact if_neg test

theorem edge134T (q : Input) (test : q.event 24 ≥ 4#64) :
    Edge q (.g134) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 4#64 then .bad else .g135 : Gate) = _
  exact if_pos test

theorem edge134F (q : Input) (test : ¬ (q.event 24 ≥ 4#64)) :
    Edge q (.g134) (.g135) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 4#64 then .bad else .g135 : Gate) = _
  exact if_neg test

theorem edge135 (q : Input) :
    Edge q (.g135) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge137T (q : Input) (test : q.event 8 ≠ 18#64) :
    Edge q (.g137) (.g141) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 18#64 then .g141 else .g138 : Gate) = _
  exact if_pos test

theorem edge137F (q : Input) (test : ¬ (q.event 8 ≠ 18#64)) :
    Edge q (.g137) (.g138) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 18#64 then .g141 else .g138 : Gate) = _
  exact if_neg test

theorem edge138T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g138) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g139 : Gate) = _
  exact if_pos test

theorem edge138F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g138) (.g139) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g139 : Gate) = _
  exact if_neg test

theorem edge139 (q : Input) :
    Edge q (.g139) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge141T (q : Input) (test : q.event 8 ≠ 19#64) :
    Edge q (.g141) (.g150) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 19#64 then .g150 else .g142 : Gate) = _
  exact if_pos test

theorem edge141F (q : Input) (test : ¬ (q.event 8 ≠ 19#64)) :
    Edge q (.g141) (.g142) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 19#64 then .g150 else .g142 : Gate) = _
  exact if_neg test

theorem edge142T (q : Input) (test : q.event 0 < 160#64) :
    Edge q (.g142) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 160#64 then .bad else .g143 : Gate) = _
  exact if_pos test

theorem edge142F (q : Input) (test : ¬ (q.event 0 < 160#64)) :
    Edge q (.g142) (.g143) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 160#64 then .bad else .g143 : Gate) = _
  exact if_neg test

theorem edge143T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 < 1#64) :
    Edge q (.g143) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g145 : Gate) = _
  exact if_pos test

theorem edge143F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 < 1#64)) :
    Edge q (.g143) (.g145) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g145 : Gate) = _
  exact if_neg test

theorem edge145T (q : Input) (test : q.event 16 ≥ 257#64) :
    Edge q (.g145) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g146 : Gate) = _
  exact if_pos test

theorem edge145F (q : Input) (test : ¬ (q.event 16 ≥ 257#64)) :
    Edge q (.g145) (.g146) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g146 : Gate) = _
  exact if_neg test

theorem edge146T (q : Input) (test : (q.event 0 - 160#64) < q.event 16) :
    Edge q (.g146) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 160#64) < q.event 16 then .bad else .g148 : Gate) = _
  exact if_pos test

theorem edge146F (q : Input) (test : ¬ ((q.event 0 - 160#64) < q.event 16)) :
    Edge q (.g146) (.g148) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 160#64) < q.event 16 then .bad else .g148 : Gate) = _
  exact if_neg test

theorem edge148 (q : Input) :
    Edge q (.g148) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge150T (q : Input) (test : q.event 8 ≠ 20#64) :
    Edge q (.g150) (.g165) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 20#64 then .g165 else .g151 : Gate) = _
  exact if_pos test

theorem edge150F (q : Input) (test : ¬ (q.event 8 ≠ 20#64)) :
    Edge q (.g150) (.g151) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 20#64 then .g165 else .g151 : Gate) = _
  exact if_neg test

theorem edge151T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g151) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g152 : Gate) = _
  exact if_pos test

theorem edge151F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g151) (.g152) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g152 : Gate) = _
  exact if_neg test

theorem edge152T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 ≥ 4#64) :
    Edge q (.g152) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 ≥ 4#64 then .bad else .g154 : Gate) = _
  exact if_pos test

theorem edge152F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 ≥ 4#64)) :
    Edge q (.g152) (.g154) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 ≥ 4#64 then .bad else .g154 : Gate) = _
  exact if_neg test

theorem edge154T (q : Input) (test : q.event 16 = 0#64) :
    Edge q (.g154) (.g158) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 = 0#64 then .g158 else .g155 : Gate) = _
  exact if_pos test

theorem edge154F (q : Input) (test : ¬ (q.event 16 = 0#64)) :
    Edge q (.g154) (.g155) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 = 0#64 then .g158 else .g155 : Gate) = _
  exact if_neg test

theorem edge155T (q : Input) (test : q.state 1216 = 0#64) :
    Edge q (.g155) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1216 = 0#64 then .bad else .g158 : Gate) = _
  exact if_pos test

theorem edge155F (q : Input) (test : ¬ (q.state 1216 = 0#64)) :
    Edge q (.g155) (.g158) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1216 = 0#64 then .bad else .g158 : Gate) = _
  exact if_neg test

theorem edge158T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 < 1#64) :
    Edge q (.g158) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g160 : Gate) = _
  exact if_pos test

theorem edge158F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 < 1#64)) :
    Edge q (.g158) (.g160) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g160 : Gate) = _
  exact if_neg test

theorem edge160T (q : Input) (test : q.event 24 ≥ 257#64) :
    Edge q (.g160) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 257#64 then .bad else .g161 : Gate) = _
  exact if_pos test

theorem edge160F (q : Input) (test : ¬ (q.event 24 ≥ 257#64)) :
    Edge q (.g160) (.g161) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 257#64 then .bad else .g161 : Gate) = _
  exact if_neg test

theorem edge161T (q : Input) (test : (q.event 0 - 32#64) < q.event 24) :
    Edge q (.g161) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g163 : Gate) = _
  exact if_pos test

theorem edge161F (q : Input) (test : ¬ ((q.event 0 - 32#64) < q.event 24)) :
    Edge q (.g161) (.g163) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g163 : Gate) = _
  exact if_neg test

theorem edge163 (q : Input) :
    Edge q (.g163) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge165T (q : Input) (test : q.event 8 ≠ 21#64) :
    Edge q (.g165) (.g173) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 21#64 then .g173 else .g166 : Gate) = _
  exact if_pos test

theorem edge165F (q : Input) (test : ¬ (q.event 8 ≠ 21#64)) :
    Edge q (.g165) (.g166) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 21#64 then .g173 else .g166 : Gate) = _
  exact if_neg test

theorem edge166T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 < 1#64) :
    Edge q (.g166) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g168 : Gate) = _
  exact if_pos test

theorem edge166F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 < 1#64)) :
    Edge q (.g166) (.g168) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g168 : Gate) = _
  exact if_neg test

theorem edge168T (q : Input) (test : q.event 16 ≥ 257#64) :
    Edge q (.g168) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g169 : Gate) = _
  exact if_pos test

theorem edge168F (q : Input) (test : ¬ (q.event 16 ≥ 257#64)) :
    Edge q (.g168) (.g169) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g169 : Gate) = _
  exact if_neg test

theorem edge169T (q : Input) (test : (q.event 0 - 24#64) < q.event 16) :
    Edge q (.g169) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g171 : Gate) = _
  exact if_pos test

theorem edge169F (q : Input) (test : ¬ ((q.event 0 - 24#64) < q.event 16)) :
    Edge q (.g169) (.g171) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g171 : Gate) = _
  exact if_neg test

theorem edge171 (q : Input) :
    Edge q (.g171) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge173T (q : Input) (test : q.event 8 ≠ 22#64) :
    Edge q (.g173) (.g198) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 22#64 then .g198 else .g174 : Gate) = _
  exact if_pos test

theorem edge173F (q : Input) (test : ¬ (q.event 8 ≠ 22#64)) :
    Edge q (.g173) (.g174) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 22#64 then .g198 else .g174 : Gate) = _
  exact if_neg test

end Libp2p.CheckEvent
