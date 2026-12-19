import Proofs.CheckEventRoute

namespace Libp2p.CheckEvent
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem edge89T (q : Input) (test : q.event 8 ≠ 13#64) :
    Edge q (.g89) (.g97) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 13#64 then .g97 else .g90 : Gate) = _
  exact if_pos test

theorem edge89F (q : Input) (test : ¬ (q.event 8 ≠ 13#64)) :
    Edge q (.g89) (.g90) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 13#64 then .g97 else .g90 : Gate) = _
  exact if_neg test

theorem edge90T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 < 1#64) :
    Edge q (.g90) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g92 : Gate) = _
  exact if_pos test

theorem edge90F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 < 1#64)) :
    Edge q (.g90) (.g92) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g92 : Gate) = _
  exact if_neg test

theorem edge92T (q : Input) (test : q.event 16 ≥ 257#64) :
    Edge q (.g92) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g93 : Gate) = _
  exact if_pos test

theorem edge92F (q : Input) (test : ¬ (q.event 16 ≥ 257#64)) :
    Edge q (.g92) (.g93) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g93 : Gate) = _
  exact if_neg test

theorem edge93T (q : Input) (test : (q.event 0 - 24#64) < q.event 16) :
    Edge q (.g93) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g95 : Gate) = _
  exact if_pos test

theorem edge93F (q : Input) (test : ¬ ((q.event 0 - 24#64) < q.event 16)) :
    Edge q (.g93) (.g95) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g95 : Gate) = _
  exact if_neg test

theorem edge95 (q : Input) :
    Edge q (.g95) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge97T (q : Input) (test : q.event 8 ≠ 14#64) :
    Edge q (.g97) (.g105) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 14#64 then .g105 else .g98 : Gate) = _
  exact if_pos test

theorem edge97F (q : Input) (test : ¬ (q.event 8 ≠ 14#64)) :
    Edge q (.g97) (.g98) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 14#64 then .g105 else .g98 : Gate) = _
  exact if_neg test

theorem edge98T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 < 1#64) :
    Edge q (.g98) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g100 : Gate) = _
  exact if_pos test

theorem edge98F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 < 1#64)) :
    Edge q (.g98) (.g100) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g100 : Gate) = _
  exact if_neg test

theorem edge100T (q : Input) (test : q.event 16 ≥ 257#64) :
    Edge q (.g100) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g101 : Gate) = _
  exact if_pos test

theorem edge100F (q : Input) (test : ¬ (q.event 16 ≥ 257#64)) :
    Edge q (.g100) (.g101) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 257#64 then .bad else .g101 : Gate) = _
  exact if_neg test

theorem edge101T (q : Input) (test : (q.event 0 - 24#64) < q.event 16) :
    Edge q (.g101) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g103 : Gate) = _
  exact if_pos test

theorem edge101F (q : Input) (test : ¬ ((q.event 0 - 24#64) < q.event 16)) :
    Edge q (.g101) (.g103) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 24#64) < q.event 16 then .bad else .g103 : Gate) = _
  exact if_neg test

theorem edge103 (q : Input) :
    Edge q (.g103) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge105T (q : Input) (test : q.event 8 ≠ 15#64) :
    Edge q (.g105) (.g123) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 15#64 then .g123 else .g106 : Gate) = _
  exact if_pos test

theorem edge105F (q : Input) (test : ¬ (q.event 8 ≠ 15#64)) :
    Edge q (.g105) (.g106) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 15#64 then .g123 else .g106 : Gate) = _
  exact if_neg test

theorem edge106T (q : Input) (test : q.event 0 < 72#64) :
    Edge q (.g106) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 72#64 then .bad else .g107 : Gate) = _
  exact if_pos test

theorem edge106F (q : Input) (test : ¬ (q.event 0 < 72#64)) :
    Edge q (.g106) (.g107) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 72#64 then .bad else .g107 : Gate) = _
  exact if_neg test

theorem edge107T (q : Input) (safety : 24 ≤ q.extent.toNat) (test : q.event 16 < 1#64) :
    Edge q (.g107) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g109 : Gate) = _
  exact if_pos test

theorem edge107F (q : Input) (safety : 24 ≤ q.extent.toNat) (test : ¬ (q.event 16 < 1#64)) :
    Edge q (.g107) (.g109) := by
  refine ⟨safety, ?_⟩
  change (if q.event 16 < 1#64 then .bad else .g109 : Gate) = _
  exact if_neg test

theorem edge109T (q : Input) (test : q.event 16 ≥ 33#64) :
    Edge q (.g109) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 33#64 then .bad else .g110 : Gate) = _
  exact if_pos test

theorem edge109F (q : Input) (test : ¬ (q.event 16 ≥ 33#64)) :
    Edge q (.g109) (.g110) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 16 ≥ 33#64 then .bad else .g110 : Gate) = _
  exact if_neg test

theorem edge110T (q : Input) (safety : 64 ≤ q.extent.toNat) (test : q.event 56 < 1#64) :
    Edge q (.g110) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 < 1#64 then .bad else .g112 : Gate) = _
  exact if_pos test

theorem edge110F (q : Input) (safety : 64 ≤ q.extent.toNat) (test : ¬ (q.event 56 < 1#64)) :
    Edge q (.g110) (.g112) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 < 1#64 then .bad else .g112 : Gate) = _
  exact if_neg test

theorem edge112T (q : Input) (test : q.event 56 ≥ 257#64) :
    Edge q (.g112) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 56 ≥ 257#64 then .bad else .g113 : Gate) = _
  exact if_pos test

theorem edge112F (q : Input) (test : ¬ (q.event 56 ≥ 257#64)) :
    Edge q (.g112) (.g113) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 56 ≥ 257#64 then .bad else .g113 : Gate) = _
  exact if_neg test

theorem edge113T (q : Input) (test : (q.event 0 - 72#64) < q.event 56) :
    Edge q (.g113) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 72#64) < q.event 56 then .bad else .g115 : Gate) = _
  exact if_pos test

theorem edge113F (q : Input) (test : ¬ ((q.event 0 - 72#64) < q.event 56)) :
    Edge q (.g113) (.g115) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 72#64) < q.event 56 then .bad else .g115 : Gate) = _
  exact if_neg test

theorem edge115T (q : Input) (safety : 72 ≤ q.extent.toNat) (test : q.state 696 < q.event 64) :
    Edge q (.g115) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.state 696 < q.event 64 then .bad else .g120 : Gate) = _
  exact if_pos test

theorem edge115F (q : Input) (safety : 72 ≤ q.extent.toNat) (test : ¬ (q.state 696 < q.event 64)) :
    Edge q (.g115) (.g120) := by
  refine ⟨safety, ?_⟩
  change (if q.state 696 < q.event 64 then .bad else .g120 : Gate) = _
  exact if_neg test

theorem edge120T (q : Input) (test : (((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64) :
    Edge q (.g120) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64 then .bad else .g121 : Gate) = _
  exact if_pos test

theorem edge120F (q : Input) (test : ¬ ((((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64)) :
    Edge q (.g120) (.g121) := by
  refine ⟨trivial, ?_⟩
  change (if (((q.event 0 - 72#64) - q.event 56) &&& 18446744073709551608#64) < q.event 64 then .bad else .g121 : Gate) = _
  exact if_neg test

theorem edge121 (q : Input) :
    Edge q (.g121) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge123T (q : Input) (test : q.event 8 ≠ 16#64) :
    Edge q (.g123) (.g130) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 16#64 then .g130 else .g124 : Gate) = _
  exact if_pos test

theorem edge123F (q : Input) (test : ¬ (q.event 8 ≠ 16#64)) :
    Edge q (.g123) (.g124) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 16#64 then .g130 else .g124 : Gate) = _
  exact if_neg test

theorem edge124T (q : Input) (test : q.event 0 < 64#64) :
    Edge q (.g124) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 64#64 then .bad else .g125 : Gate) = _
  exact if_pos test

theorem edge124F (q : Input) (test : ¬ (q.event 0 < 64#64)) :
    Edge q (.g124) (.g125) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 64#64 then .bad else .g125 : Gate) = _
  exact if_neg test

theorem edge125T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 < 1#64) :
    Edge q (.g125) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g127 : Gate) = _
  exact if_pos test

theorem edge125F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 < 1#64)) :
    Edge q (.g125) (.g127) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g127 : Gate) = _
  exact if_neg test

theorem edge127T (q : Input) (test : q.event 24 ≥ 33#64) :
    Edge q (.g127) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 33#64 then .bad else .g128 : Gate) = _
  exact if_pos test

theorem edge127F (q : Input) (test : ¬ (q.event 24 ≥ 33#64)) :
    Edge q (.g127) (.g128) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 33#64 then .bad else .g128 : Gate) = _
  exact if_neg test

theorem edge128 (q : Input) :
    Edge q (.g128) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge130T (q : Input) (test : q.event 8 ≠ 17#64) :
    Edge q (.g130) (.g137) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 17#64 then .g137 else .g131 : Gate) = _
  exact if_pos test

theorem edge130F (q : Input) (test : ¬ (q.event 8 ≠ 17#64)) :
    Edge q (.g130) (.g131) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 17#64 then .g137 else .g131 : Gate) = _
  exact if_neg test

theorem edge131T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g131) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g132 : Gate) = _
  exact if_pos test

theorem edge131F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g131) (.g132) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g132 : Gate) = _
  exact if_neg test

end Libp2p.CheckEvent
