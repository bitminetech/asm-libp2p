import Proofs.CheckEventRoute

namespace Libp2p.CheckEvent
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem edge40T (q : Input) (safety : 120 ≤ q.extent.toNat) (test : q.event 112 ≥ 2#64) :
    Edge q (.g40) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 112 ≥ 2#64 then .bad else .g42 : Gate) = _
  exact if_pos test

theorem edge40F (q : Input) (safety : 120 ≤ q.extent.toNat) (test : ¬ (q.event 112 ≥ 2#64)) :
    Edge q (.g40) (.g42) := by
  refine ⟨safety, ?_⟩
  change (if q.event 112 ≥ 2#64 then .bad else .g42 : Gate) = _
  exact if_neg test

theorem edge42T (q : Input) (test : q.event 112 = 0#64) :
    Edge q (.g42) (.g46) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 112 = 0#64 then .g46 else .g43 : Gate) = _
  exact if_pos test

theorem edge42F (q : Input) (test : ¬ (q.event 112 = 0#64)) :
    Edge q (.g42) (.g43) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 112 = 0#64 then .g46 else .g43 : Gate) = _
  exact if_neg test

theorem edge43T (q : Input) (test : q.state 1520 = 0#64) :
    Edge q (.g43) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1520 = 0#64 then .bad else .g46 : Gate) = _
  exact if_pos test

theorem edge43F (q : Input) (test : ¬ (q.state 1520 = 0#64)) :
    Edge q (.g43) (.g46) := by
  refine ⟨trivial, ?_⟩
  change (if q.state 1520 = 0#64 then .bad else .g46 : Gate) = _
  exact if_neg test

theorem edge46 (q : Input) :
    Edge q (.g46) (.address) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge48T (q : Input) (test : q.event 8 ≠ 8#64) :
    Edge q (.g48) (.g51) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 8#64 then .g51 else .g49 : Gate) = _
  exact if_pos test

theorem edge48F (q : Input) (test : ¬ (q.event 8 ≠ 8#64)) :
    Edge q (.g48) (.g49) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 8#64 then .g51 else .g49 : Gate) = _
  exact if_neg test

theorem edge49 (q : Input) :
    Edge q (.g49) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge51T (q : Input) (test : q.event 8 ≠ 9#64) :
    Edge q (.g51) (.g76) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 9#64 then .g76 else .g52 : Gate) = _
  exact if_pos test

theorem edge51F (q : Input) (test : ¬ (q.event 8 ≠ 9#64)) :
    Edge q (.g51) (.g52) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 9#64 then .g76 else .g52 : Gate) = _
  exact if_neg test

theorem edge52T (q : Input) (test : q.event 0 < 40#64) :
    Edge q (.g52) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 40#64 then .bad else .g53 : Gate) = _
  exact if_pos test

theorem edge52F (q : Input) (test : ¬ (q.event 0 < 40#64)) :
    Edge q (.g52) (.g53) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 40#64 then .bad else .g53 : Gate) = _
  exact if_neg test

theorem edge53T (q : Input) (safety : 40 ≤ q.extent.toNat) (test : q.event 32 < 1#64) :
    Edge q (.g53) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event 32 < 1#64 then .bad else .g55 : Gate) = _
  exact if_pos test

theorem edge53F (q : Input) (safety : 40 ≤ q.extent.toNat) (test : ¬ (q.event 32 < 1#64)) :
    Edge q (.g53) (.g55) := by
  refine ⟨safety, ?_⟩
  change (if q.event 32 < 1#64 then .bad else .g55 : Gate) = _
  exact if_neg test

theorem edge55T (q : Input) (test : q.event 32 ≥ 5#64) :
    Edge q (.g55) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 32 ≥ 5#64 then .bad else .g56 : Gate) = _
  exact if_pos test

theorem edge55F (q : Input) (test : ¬ (q.event 32 ≥ 5#64)) :
    Edge q (.g55) (.g56) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 32 ≥ 5#64 then .bad else .g56 : Gate) = _
  exact if_neg test

theorem edge56 (q : Input) :
    Edge q (.g56) (.g59 40 (q.field 32)) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge59T (q : Input) (off n : Nat) (test : (q.event 0 - word off) < 136#64) :
    Edge q (.g59 off n) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - word off) < 136#64 then .bad else .g60 off n : Gate) = _
  exact if_pos test

theorem edge59F (q : Input) (off n : Nat) (test : ¬ ((q.event 0 - word off) < 136#64)) :
    Edge q (.g59 off n) (.g60 off n) := by
  refine ⟨trivial, ?_⟩
  change (if (q.event 0 - word off) < 136#64 then .bad else .g60 off n : Gate) = _
  exact if_neg test

theorem edge60T (q : Input) (off n : Nat) (safety : off + 8 ≤ q.extent.toNat ∧ off % 8 = 0) (test : q.event off < 1#64) :
    Edge q (.g60 off n) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if q.event off < 1#64 then .bad else .g62 off n : Gate) = _
  exact if_pos test

theorem edge60F (q : Input) (off n : Nat) (safety : off + 8 ≤ q.extent.toNat ∧ off % 8 = 0) (test : ¬ (q.event off < 1#64)) :
    Edge q (.g60 off n) (.g62 off n) := by
  refine ⟨safety, ?_⟩
  change (if q.event off < 1#64 then .bad else .g62 off n : Gate) = _
  exact if_neg test

theorem edge62T (q : Input) (off n : Nat) (test : q.event off ≥ 129#64) :
    Edge q (.g62 off n) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event off ≥ 129#64 then .bad else .g63 off n : Gate) = _
  exact if_pos test

theorem edge62F (q : Input) (off n : Nat) (test : ¬ (q.event off ≥ 129#64)) :
    Edge q (.g62 off n) (.g63 off n) := by
  refine ⟨trivial, ?_⟩
  change (if q.event off ≥ 129#64 then .bad else .g63 off n : Gate) = _
  exact if_neg test

theorem edge63 (q : Input) (off n : Nat) :
    Edge q (.g63 off n) (.g65 off n (off+8) (q.field off)) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge65T (q : Input) (off n pos len : Nat) (safety : pos < q.extent.toNat) (test : (q.octet pos).setWidth 64 = 10#64) :
    Edge q (.g65 off n pos len) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if (q.octet pos).setWidth 64 = 10#64 then .bad else .g67 off n pos len : Gate) = _
  exact if_pos test

theorem edge65F (q : Input) (off n pos len : Nat) (safety : pos < q.extent.toNat) (test : ¬ ((q.octet pos).setWidth 64 = 10#64)) :
    Edge q (.g65 off n pos len) (.g67 off n pos len) := by
  refine ⟨safety, ?_⟩
  change (if (q.octet pos).setWidth 64 = 10#64 then .bad else .g67 off n pos len : Gate) = _
  exact if_neg test

theorem edge67T (q : Input) (off n pos len : Nat) (safety : 0 < len) (test : (word len - 1#64) ≠ 0#64) :
    Edge q (.g67 off n pos len) (.g65 off n (pos+1) (len-1)) := by
  refine ⟨safety, ?_⟩
  change (if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n : Gate) = _
  exact if_pos test

theorem edge67F (q : Input) (off n pos len : Nat) (safety : 0 < len) (test : ¬ ((word len - 1#64) ≠ 0#64)) :
    Edge q (.g67 off n pos len) (.g70 off n) := by
  refine ⟨safety, ?_⟩
  change (if (word len - 1#64) ≠ 0#64 then .g65 off n (pos+1) (len-1) else .g70 off n : Gate) = _
  exact if_neg test

theorem edge70T (q : Input) (off n : Nat) (safety : 0 < n) (test : (word n - 1#64) ≠ 0#64) :
    Edge q (.g70 off n) (.g59 (off+136) (n-1)) := by
  refine ⟨safety, ?_⟩
  change (if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74 : Gate) = _
  exact if_pos test

theorem edge70F (q : Input) (off n : Nat) (safety : 0 < n) (test : ¬ ((word n - 1#64) ≠ 0#64)) :
    Edge q (.g70 off n) (.g74) := by
  refine ⟨safety, ?_⟩
  change (if (word n - 1#64) ≠ 0#64 then .g59 (off+136) (n-1) else .g74 : Gate) = _
  exact if_neg test

theorem edge74 (q : Input) :
    Edge q (.g74) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge76T (q : Input) (test : q.event 8 ≠ 10#64) :
    Edge q (.g76) (.g83) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 10#64 then .g83 else .g77 : Gate) = _
  exact if_pos test

theorem edge76F (q : Input) (test : ¬ (q.event 8 ≠ 10#64)) :
    Edge q (.g76) (.g77) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 10#64 then .g83 else .g77 : Gate) = _
  exact if_neg test

theorem edge77T (q : Input) (test : q.event 0 < 32#64) :
    Edge q (.g77) (.bad) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g78 : Gate) = _
  exact if_pos test

theorem edge77F (q : Input) (test : ¬ (q.event 0 < 32#64)) :
    Edge q (.g77) (.g78) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 0 < 32#64 then .bad else .g78 : Gate) = _
  exact if_neg test

theorem edge78T (q : Input) (safety : 32 ≤ q.extent.toNat) (test : (q.event 0 - 32#64) < q.event 24) :
    Edge q (.g78) (.bad) := by
  refine ⟨safety, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g81 : Gate) = _
  exact if_pos test

theorem edge78F (q : Input) (safety : 32 ≤ q.extent.toNat) (test : ¬ ((q.event 0 - 32#64) < q.event 24)) :
    Edge q (.g78) (.g81) := by
  refine ⟨safety, ?_⟩
  change (if (q.event 0 - 32#64) < q.event 24 then .bad else .g81 : Gate) = _
  exact if_neg test

theorem edge81 (q : Input) :
    Edge q (.g81) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge83T (q : Input) (test : q.event 8 ≠ 11#64) :
    Edge q (.g83) (.g86) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 11#64 then .g86 else .g84 : Gate) = _
  exact if_pos test

theorem edge83F (q : Input) (test : ¬ (q.event 8 ≠ 11#64)) :
    Edge q (.g83) (.g84) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 11#64 then .g86 else .g84 : Gate) = _
  exact if_neg test

theorem edge84 (q : Input) :
    Edge q (.g84) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

theorem edge86T (q : Input) (test : q.event 8 ≠ 12#64) :
    Edge q (.g86) (.g89) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 12#64 then .g89 else .g87 : Gate) = _
  exact if_pos test

theorem edge86F (q : Input) (test : ¬ (q.event 8 ≠ 12#64)) :
    Edge q (.g86) (.g87) := by
  refine ⟨trivial, ?_⟩
  change (if q.event 8 ≠ 12#64 then .g89 else .g87 : Gate) = _
  exact if_neg test

theorem edge87 (q : Input) :
    Edge q (.g87) (.ok) := by
  refine ⟨trivial, ?_⟩
  rfl

end Libp2p.CheckEvent
