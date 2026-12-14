import Proofs.QAckedARM64Return
import Requirements.QAckedARM64Equal

namespace Libp2p.QAcked.ARM64

open Arm64
open QStreamBind (stateStartField stateCountField mapField)

variable [placement : Placement]

set_option maxHeartbeats 3000000

omit placement in
private theorem stack (s : State) (q : QStreamOf.Lookup)
    (i : Fin 14) (write : Bool) : AuthorizedAccess s q (slot s i) 8 write :=
  .inl ⟨rfl, i, rfl⟩

omit placement in
private theorem input (s : State) (q : QStreamOf.Lookup) :
    AuthorizedAccess s q (ack s) 8 false ∧
      AuthorizedAccess s q (ack s + 8#64) 8 false :=
  ⟨.inr (.inl ⟨rfl, rfl, .inl rfl⟩), .inr (.inl ⟨rfl, rfl, .inr rfl⟩)⟩

omit placement in
private theorem state_access (s : State) (q : QStreamOf.Lookup) (offset n : Nat)
    (fits : offset + n ≤ q.extent) (aligned : offset % n = 0) (word : n = 4 ∨ n = 8) :
    AuthorizedAccess s q (field s offset) n false :=
  .inr (.inr (.inl ⟨rfl, word, offset, fits, aligned, rfl⟩))

omit placement in
private theorem flight_access (s : State) (q : QStreamOf.Lookup) (present : q.result ≠ 0) :
    AuthorizedAccess s q (flight s q) 8 false ∧ AuthorizedAccess s q (flight s q) 8 true :=
  ⟨state_access s q _ 8 (flight_fits q present).1 (flight_fits q present).2 (.inr rfl),
    .inr (.inr (.inr ⟨rfl, rfl, present, rfl⟩))⟩

omit placement in
private theorem setup_footprint {base : Val} {s : State} {q : QStreamOf.Lookup}
    {event : Access} (member : event ∈ setupTrace base s) {p n w}
    (access : (p,n,w) ∈ event.2) : AuthorizedAccess s q p n w := by
  obtain ⟨i, bound, rfl⟩ := List.mem_map.mp member
  have small := List.mem_range.mp bound
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pair, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at access
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 0 true
    · exact stack s q 1 true
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 2 true
    · exact stack s q 3 true
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 4 true
    · exact stack s q 5 true
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 6 true
    · exact stack s q 7 true
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 8 true
    · exact stack s q 9 true
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 10 true
    · exact stack s q 11 true
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact (input s q).1
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 12 true

omit placement in
private theorem path_cases (q : QStreamOf.Lookup) (i : Nat)
    (seen : i ∈ QStreamOf.ARM64.path q) :
    i < 23 ∧ (i = 7 → q.key < q.geometry.count) ∧
      (i = 14 ∨ i = 16 → q.index.toNat < q.geometry.count) := by
  unfold QStreamOf.ARM64.path at seen
  split at seen
  · split at seen
    · split at seen
      · split at seen <;> simp at seen <;> omega
      · simp at seen; omega
    · simp at seen; omega
  · simp at seen; omega

private theorem lookup_footprint {base : Val} {s : State} {q : QStreamOf.Lookup}
    {event : Access} (member : event ∈ lookupTrace base s q) {p n w}
    (access : (p,n,w) ∈ event.2) : AuthorizedAccess s q p n w := by
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp member
  obtain ⟨bound, key, index⟩ := path_cases q i seen
  have extent : 2008 ≤ q.extent := by
    have lower := q.layout.streams.startAfterHeader
    have upper := q.layout.streams.inState
    change 2008 ≤ q.geometry.start at lower
    omega
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at access
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 12 false
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact state_access s q stateCountField 8 (by change 1328 ≤ q.extent; omega) (by decide) (.inr rfl)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact state_access s q mapField 8 (by change 1496 ≤ q.extent; omega) (by decide) (.inr rfl)
  · rcases access with ⟨rfl, rfl, rfl⟩
    obtain ⟨fits, aligned⟩ := q.map_fits (key rfl)
    exact state_access s q _ 4 fits aligned (.inl rfl)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact state_access s q stateStartField 8 (by change 1320 ≤ q.extent; omega) (by decide) (.inr rfl)
  · rcases access with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, fits, aligned⟩ := q.record_fits (index (.inl rfl))
    refine state_access s q (q.slot + QStreamOf.liveField) 4 ?_ ?_ (.inl rfl)
    · unfold QStreamOf.liveField; omega
    · unfold QStreamOf.liveField; omega
  · rcases access with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, fits, aligned⟩ := q.record_fits (index (.inr rfl))
    refine state_access s q (q.slot + QStreamOf.idField) 8 ?_ ?_ (.inr rfl)
    · unfold QStreamOf.idField; omega
    · unfold QStreamOf.idField; omega
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 13 true

omit placement in
private theorem update_footprint {base : Val} {s : State} {q : QStreamOf.Lookup}
    {event : Access} (member : event ∈ updateTrace base s q) {p n w}
    (access : (p,n,w) ∈ event.2) : AuthorizedAccess s q p n w := by
  rw [updateTrace, List.mem_append] at member
  rcases member with initial | modifying
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at initial
    rcases initial with rfl | rfl <;>
       simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 13 false
  · by_cases miss : q.result = 0
    · simp only [if_pos miss, List.not_mem_nil] at modifying
    · simp only [if_neg miss, List.mem_cons, List.not_mem_nil, or_false] at modifying
      rcases modifying with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (flight_access s q miss).1
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (input s q).2
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (flight_access s q miss).2

omit placement in
private theorem restore_footprint {base : Val} {s : State} {q : QStreamOf.Lookup}
    {event : Access} (member : event ∈ restoreTrace base s) {p n w}
    (access : (p,n,w) ∈ event.2) : AuthorizedAccess s q p n w := by
  simp only [restoreTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pair, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 10 false
    · exact stack s q 11 false
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 8 false
    · exact stack s q 9 false
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 6 false
    · exact stack s q 7 false
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 4 false
    · exact stack s q 5 false
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 2 false
    · exact stack s q 3 false
  · rcases access with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact stack s q 0 false
    · exact stack s q 1 false

theorem footprint {base : Val} {s : State} {q : QStreamOf.Lookup}
    {event : Access} (member : event ∈ fullTrace base s q) {p n w}
    (access : (p,n,w) ∈ event.2) : AuthorizedAccess s q p n w := by
  simp only [fullTrace, finish_trace, List.mem_append] at member
  rcases member with setup | callee | update | restore
  · exact setup_footprint setup access
  · exact lookup_footprint callee access
  · exact update_footprint update access
  · exact restore_footprint restore access

end Libp2p.QAcked.ARM64
