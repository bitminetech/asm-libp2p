import Requirements.QAckedX86_64Equal

namespace Libp2p.QAcked.X86_64

open X86
open QStreamBind (stateStartField stateCountField mapField)

variable [placement : Placement]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

omit placement in
private theorem stack (s : Cpu) (q : QStreamOf.Lookup)
    (i : Fin 15) (write : Bool) (returnRead : i.val = 14 → write = false) :
    AuthorizedAccess s q write (slot s i) 8 :=
  .inl ⟨rfl, i, rfl, returnRead⟩

omit placement in
private theorem input (s : Cpu) (q : QStreamOf.Lookup) :
    AuthorizedAccess s q false (ack s) 8 ∧ AuthorizedAccess s q false (ack s + 8#64) 8 :=
  ⟨.inr (.inl ⟨rfl, rfl, .inl rfl⟩), .inr (.inl ⟨rfl, rfl, .inr rfl⟩)⟩

omit placement in
private theorem state_access (s : Cpu) (q : QStreamOf.Lookup) (offset n : Nat)
    (fits : offset + n ≤ q.extent) (aligned : offset % n = 0) (word : n = 4 ∨ n = 8) :
    AuthorizedAccess s q false (field s offset) n :=
  .inr (.inr (.inl ⟨rfl, word, offset, fits, aligned, rfl⟩))

omit placement in
private theorem flight_access (s : Cpu) (q : QStreamOf.Lookup) (present : q.result ≠ 0) :
    AuthorizedAccess s q false (flight s q) 8 ∧ AuthorizedAccess s q true (flight s q) 8 :=
  ⟨state_access s q _ 8 (flight_fits q present).1 (flight_fits q present).2 (.inr rfl),
    .inr (.inr (.inr ⟨rfl, rfl, present, rfl⟩))⟩

omit placement in
private theorem setup_footprint {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    {event : Event} (member : event ∈ setupTrace base s) {w p n}
    (access : (w,p,n) ∈ event.2) : AuthorizedAccess s q w p n := by
  obtain ⟨i, bound, rfl⟩ := List.mem_map.mp member
  have small := List.mem_range.mp bound
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at access
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 13 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 12 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 11 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 10 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 9 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 8 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact (input s q).1
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 5 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 0 true (by decide)

omit placement in
theorem path_cases (q : QStreamOf.Lookup) (i : Nat)
    (seen : i ∈ QStreamOf.X86_64.path q) :
    i < 20 ∧ (i = 7 → q.key < q.geometry.count) ∧
      (i = 12 ∨ i = 14 → q.index.toNat < q.geometry.count) := by
  unfold QStreamOf.X86_64.path at seen
  split at seen
  · split at seen
    · split at seen
      · split at seen <;> simp at seen <;> omega
      · simp at seen; omega
    · simp at seen; omega
  · simp at seen; omega

private theorem lookup_footprint {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    {event : Event} (member : event ∈ lookupTrace base s q) {w p n}
    (access : (w,p,n) ∈ event.2) : AuthorizedAccess s q w p n := by
  obtain ⟨i, seen, rfl⟩ := List.mem_map.mp member
  obtain ⟨bound, key, index⟩ := path_cases q i seen
  have extent : 2008 ≤ q.extent := by
    have lower := q.layout.streams.startAfterHeader
    have upper := q.layout.streams.inState
    change 2008 ≤ q.geometry.start at lower
    omega
  have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [QStreamOf.X86_64.eventAt, QStreamOf.X86_64.stateAddr, QStreamOf.X86_64.inputAddr,
      QStreamOf.X86_64.outputAddr, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at access
  · rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 5 false (by decide)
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
    exact stack s q 6 true (by decide)
  · rcases access with ⟨rfl, rfl, rfl⟩
    simpa [slot] using stack s q 0 false (by decide)

omit placement in
private theorem finish_footprint {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    {event : Event} (member : event ∈ finishTrace base s q) {w p n}
    (access : (w,p,n) ∈ event.2) : AuthorizedAccess s q w p n := by
  simp only [finishTrace, List.mem_append] at member
  rcases member with (start | update) | restore
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    rcases access with ⟨rfl, rfl, rfl⟩
    exact stack s q 6 false (by decide)
  · by_cases miss : q.result = 0
    · simp only [if_pos miss, List.not_mem_nil] at update
    · simp only [if_neg miss, List.mem_cons, List.not_mem_nil, or_false] at update
      rcases update with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (flight_access s q miss).1
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (input s q).2
      · rcases access with ⟨rfl, rfl, rfl⟩
        exact (flight_access s q miss).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at restore
    rcases restore with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 8 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 9 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 10 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 11 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 12 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 13 false (by decide)
    · rcases access with ⟨rfl, rfl, rfl⟩
      exact stack s q 14 false (by decide)

theorem footprint {base : Val} {s : Cpu} {q : QStreamOf.Lookup}
    {event : Event} (member : event ∈ fullTrace base s q) {w p n}
    (access : (w,p,n) ∈ event.2) : AuthorizedAccess s q w p n := by
  simp only [fullTrace, List.mem_append] at member
  rcases member with setup | callee | finish
  · exact setup_footprint setup access
  · exact lookup_footprint callee access
  · exact finish_footprint finish access

end Libp2p.QAcked.X86_64
