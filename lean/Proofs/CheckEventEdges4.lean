import Proofs.CheckEventRoute

namespace Libp2p.CheckEvent
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem edge174T (q : Input) (test : q.event 0 < 56#64) :
    Edge q (.g174) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 56#64 then .bad else .g175 : Gate) = _
  exact if_pos test

theorem edge174F (q : Input) (test : ¬ (q.event 0 < 56#64)) :
    Edge q (.g174) (.g175) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 56#64 then .bad else .g175 : Gate) = _
  exact if_neg test

theorem edge175T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 < 1#64) :
    Edge q (.g175) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g177 : Gate) = _
  exact if_pos test

theorem edge175F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 < 1#64)) :
    Edge q (.g175) (.g177) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g177 : Gate) = _
  exact if_neg test

theorem edge177T (q : Input) (test : q.event 24 ≥ 257#64) :
    Edge q (.g177) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 257#64 then .bad else .g178 : Gate) = _
  exact if_pos test

theorem edge177F (q : Input) (test : ¬ (q.event 24 ≥ 257#64)) :
    Edge q (.g177) (.g178) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 257#64 then .bad else .g178 : Gate) = _
  exact if_neg test

theorem edge178T (q : Input) (test : (q.event 0 - 56#64) < q.event 24) :
    Edge q (.g178) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 56#64) < q.event 24 then .bad else .g180 : Gate) = _
  exact if_pos test

theorem edge178F (q : Input) (test : ¬ ((q.event 0 - 56#64) < q.event 24)) :
    Edge q (.g178) (.g180) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 56#64) < q.event 24 then .bad else .g180 : Gate) = _
  exact if_neg test

theorem edge180T (q : Input) (safety : 40 ≤ q.extent.toNat) (test : q.state 688 < q.event 32) :
    Edge q (.g180) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 32 then .bad else .g185 : Gate) = _
  exact if_pos test

theorem edge180F (q : Input) (safety : 40 ≤ q.extent.toNat) (test : ¬ (q.state 688 < q.event 32)) :
    Edge q (.g180) (.g185) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 32 then .bad else .g185 : Gate) = _
  exact if_neg test

theorem edge185T (q : Input) (test : (((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) < q.event 32) :
    Edge q (.g185) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) < q.event 32 then .bad else .g186 : Gate) = _
  exact if_pos test

theorem edge185F (q : Input) (test : ¬ ((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) < q.event 32)) :
    Edge q (.g185) (.g186) := by
  refine ⟨trivial, ?_⟩
  change (if (((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) < q.event 32 then .bad else .g186 : Gate) = _
  exact if_neg test

theorem edge186T (q : Input) (safety : 48 ≤ q.extent.toNat) (test : q.state 688 < q.event 40) :
    Edge q (.g186) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 40 then .bad else .g190 : Gate) = _
  exact if_pos test

theorem edge186F (q : Input) (safety : 48 ≤ q.extent.toNat) (test : ¬ (q.state 688 < q.event 40)) :
    Edge q (.g186) (.g190) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 40 then .bad else .g190 : Gate) = _
  exact if_neg test

theorem edge190T (q : Input) (test : (((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) < q.event 40) :
    Edge q (.g190) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) < q.event 40 then .bad else .g191 : Gate) = _
  exact if_pos test

theorem edge190F (q : Input) (test : ¬ ((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) < q.event 40)) :
    Edge q (.g190) (.g191) := by
  refine ⟨trivial, ?_⟩
  change (if (((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) < q.event 40 then .bad else .g191 : Gate) = _
  exact if_neg test

theorem edge191T (q : Input) (safety : 56 ≤ q.extent.toNat) (test : q.state 688 < q.event 48) :
    Edge q (.g191) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 48 then .bad else .g195 : Gate) = _
  exact if_pos test

theorem edge191F (q : Input) (safety : 56 ≤ q.extent.toNat) (test : ¬ (q.state 688 < q.event 48)) :
    Edge q (.g191) (.g195) := by
  refine ⟨safety, ?_⟩
  change (if q.state 688 < q.event 48 then .bad else .g195 : Gate) = _
  exact if_neg test

theorem edge195T (q : Input) (test : (((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) - q.event 40) &&& 18446744073709551608#64) < q.event 48) :
    Edge q (.g195) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) - q.event 40) &&& 18446744073709551608#64) < q.event 48 then .bad else .g196 : Gate) = _
  exact if_pos test

theorem edge195F (q : Input) (test : ¬ ((((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) - q.event 40) &&& 18446744073709551608#64) < q.event 48)) :
    Edge q (.g195) (.g196) := by
  refine ⟨trivial, ?_⟩
  change (if (((((((q.event 0 - 56#64) - q.event 24) &&& 18446744073709551608#64) - q.event 32) &&& 18446744073709551608#64) - q.event 40) &&& 18446744073709551608#64) < q.event 48 then .bad else .g196 : Gate) = _
  exact if_neg test

theorem edge196 (q : Input) :
    Edge q (.g196) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge198T (q : Input) (test : q.event 8 ≠ 23#64) :
    Edge q (.g198) (.g210) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 23#64 then .g210 else .g199 : Gate) = _
  exact if_pos test

theorem edge198F (q : Input) (test : ¬ (q.event 8 ≠ 23#64)) :
    Edge q (.g198) (.g199) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 23#64 then .g210 else .g199 : Gate) = _
  exact if_neg test

theorem edge199T (q : Input) (test : q.event 0 < 40#64) :
    Edge q (.g199) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 40#64 then .bad else .g200 : Gate) = _
  exact if_pos test

theorem edge199F (q : Input) (test : ¬ (q.event 0 < 40#64)) :
    Edge q (.g199) (.g200) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 40#64 then .bad else .g200 : Gate) = _
  exact if_neg test

theorem edge200T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : q.event 24 < 1#64) :
    Edge q (.g200) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g202 : Gate) = _
  exact if_pos test

theorem edge200F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ (q.event 24 < 1#64)) :
    Edge q (.g200) (.g202) := by
  refine ⟨safety, ?_⟩
  change (if q.event 24 < 1#64 then .bad else .g202 : Gate) = _
  exact if_neg test

theorem edge202T (q : Input) (test : q.event 24 ≥ 3#64) :
    Edge q (.g202) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 3#64 then .bad else .g203 : Gate) = _
  exact if_pos test

theorem edge202F (q : Input) (test : ¬ (q.event 24 ≥ 3#64)) :
    Edge q (.g202) (.g203) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 24 ≥ 3#64 then .bad else .g203 : Gate) = _
  exact if_neg test

theorem edge203T (q : Input) (safety : 40 ≤ q.extent.toNat) (test : q.event 32 < 1#64) :
    Edge q (.g203) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 32 < 1#64 then .bad else .g205 : Gate) = _
  exact if_pos test

theorem edge203F (q : Input) (safety : 40 ≤ q.extent.toNat) (test : ¬ (q.event 32 < 1#64)) :
    Edge q (.g203) (.g205) := by
  refine ⟨safety, ?_⟩
  change (if q.event 32 < 1#64 then .bad else .g205 : Gate) = _
  exact if_neg test

theorem edge205T (q : Input) (test : q.event 32 ≥ 257#64) :
    Edge q (.g205) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 32 ≥ 257#64 then .bad else .g206 : Gate) = _
  exact if_pos test

theorem edge205F (q : Input) (test : ¬ (q.event 32 ≥ 257#64)) :
    Edge q (.g205) (.g206) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 32 ≥ 257#64 then .bad else .g206 : Gate) = _
  exact if_neg test

theorem edge206T (q : Input) (test : (q.event 0 - 40#64) < q.event 32) :
    Edge q (.g206) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 40#64) < q.event 32 then .bad else .g208 : Gate) = _
  exact if_pos test

theorem edge206F (q : Input) (test : ¬ ((q.event 0 - 40#64) < q.event 32)) :
    Edge q (.g206) (.g208) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 40#64) < q.event 32 then .bad else .g208 : Gate) = _
  exact if_neg test

theorem edge208 (q : Input) :
    Edge q (.g208) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge210T (q : Input) (test : q.event 8 ≠ 24#64) :
    Edge q (.g210) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 24#64 then .bad else .g211 : Gate) = _
  exact if_pos test

theorem edge210F (q : Input) (test : ¬ (q.event 8 ≠ 24#64)) :
    Edge q (.g210) (.g211) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 24#64 then .bad else .g211 : Gate) = _
  exact if_neg test

theorem edge211T (q : Input) (test : q.event 0 < 64#64) :
    Edge q (.g211) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 64#64 then .bad else .g212 : Gate) = _
  exact if_pos test

theorem edge211F (q : Input) (test : ¬ (q.event 0 < 64#64)) :
    Edge q (.g211) (.g212) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 64#64 then .bad else .g212 : Gate) = _
  exact if_neg test

theorem edge212T (q : Input) (test : q.state 1520 = 0#64) :
    Edge q (.g212) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1520 = 0#64 then .bad else .g214 : Gate) = _
  exact if_pos test

theorem edge212F (q : Input) (test : ¬ (q.state 1520 = 0#64)) :
    Edge q (.g212) (.g214) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1520 = 0#64 then .bad else .g214 : Gate) = _
  exact if_neg test

theorem edge214T (q : Input) (test : q.event 0 ≥ 65601#64) :
    Edge q (.g214) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 ≥ 65601#64 then .bad else .g215 : Gate) = _
  exact if_pos test

theorem edge214F (q : Input) (test : ¬ (q.event 0 ≥ 65601#64)) :
    Edge q (.g214) (.g215) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 ≥ 65601#64 then .bad else .g215 : Gate) = _
  exact if_neg test

theorem edge215T (q : Input) (safety : 64 ≤ q.extent.toNat) (test : q.event 56 ≥ 65536#64) :
    Edge q (.g215) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 ≥ 65536#64 then .bad else .g217 : Gate) = _
  exact if_pos test

theorem edge215F (q : Input) (safety : 64 ≤ q.extent.toNat) (test : ¬ (q.event 56 ≥ 65536#64)) :
    Edge q (.g215) (.g217) := by
  refine ⟨safety, ?_⟩
  change (if q.event 56 ≥ 65536#64 then .bad else .g217 : Gate) = _
  exact if_neg test

theorem edge217T (q : Input) (test : (q.event 0 - 64#64) < q.event 56) :
    Edge q (.g217) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 64#64) < q.event 56 then .bad else .g219 : Gate) = _
  exact if_pos test

theorem edge217F (q : Input) (test : ¬ ((q.event 0 - 64#64) < q.event 56)) :
    Edge q (.g217) (.g219) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - 64#64) < q.event 56 then .bad else .g219 : Gate) = _
  exact if_neg test

theorem edge219 (q : Input) :
    Edge q (.g219) (.address) := by
  refine ⟨trivial, ?_⟩
  rfl

end Libp2p.CheckEvent
