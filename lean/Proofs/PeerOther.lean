import Models.PeerOther

namespace Libp2p.PeerOther

private def fromIndex (peer : BitVec 64) (excluded table index : Nat) (entries : List Entry) : Nat :=
  ((((entries.zipIdx index).map fun (record, i) => (table + i * stride, record)).filter
      (fun (offset, record) => qualifies peer excluded offset record)).head?.map Prod.fst).getD 0

theorem search_from_index (peer : BitVec 64) (excluded table index : Nat) (entries : List Entry) :
    (search peer excluded (table + index * stride) entries).1 =
      fromIndex peer excluded table index entries := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry entries ih =>
    have shift : table + index * stride + stride = table + (index + 1) * stride := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have tailEq := ih (index + 1)
    rw [← shift] at tailEq
    by_cases skip : table + index * stride = excluded
    · have reject : qualifies peer excluded (table + index * stride) entry ≠ true := by
        simp [qualifies, skip]
      simp only [search, if_pos skip, fromIndex, List.zipIdx_cons, List.map_cons,
        List.filter_cons, if_neg reject]
      exact tailEq
    · by_cases openPhase : entry.phase = 6#32
      · by_cases samePeer : entry.peer = peer
        · have accept : qualifies peer excluded (table + index * stride) entry = true := by
            simp [qualifies, skip, openPhase, samePeer]
          simp only [search, if_neg skip, if_neg (not_not_intro openPhase),
            if_neg (not_not_intro samePeer), fromIndex, List.zipIdx_cons, List.map_cons,
            List.filter_cons, if_pos accept]
          rfl
        · have reject : qualifies peer excluded (table + index * stride) entry ≠ true := by
            simp [qualifies, samePeer]
          simp only [search, if_neg skip, if_neg (not_not_intro openPhase), if_pos samePeer,
            fromIndex, List.zipIdx_cons, List.map_cons, List.filter_cons, if_neg reject]
          exact tailEq
      · have reject : qualifies peer excluded (table + index * stride) entry ≠ true := by
          simp [qualifies, openPhase]
        simp only [search, if_neg skip, if_pos openPhase, fromIndex, List.zipIdx_cons,
          List.map_cons, List.filter_cons, if_neg reject]
        exact tailEq

theorem search_reference (peer : BitVec 64) (excluded table : Nat) (entries : List Entry) :
    (search peer excluded table entries).1 = reference peer excluded table entries := by
  simpa [fromIndex, reference, eligible] using search_from_index peer excluded table 0 entries

theorem search_read_bound (peer : BitVec 64) (excluded cursor : Nat) (entries : List Entry) :
    (search peer excluded cursor entries).2.length ≤ 2 * entries.length := by
  induction entries generalizing cursor with
  | nil => simp [search]
  | cons entry entries ih =>
    have bound := ih (cursor + stride)
    simp only [search, List.length_cons]
    split
    · omega
    · split
      · simp only [List.length_cons]
        omega
      · split
        · simp only [List.length_cons]
          omega
        · simp <;> omega

def Read.region : Read → Nat × Nat
  | .phase address => (address, 4)
  | .peer address => (address, 8)

theorem search_regions (peer : BitVec 64) (excluded cursor : Nat)
    (entries : List Entry) {event : Read} (observed : event ∈ (search peer excluded cursor entries).2) :
    ∃ index < entries.length,
      event = .phase (cursor + index * stride + 4) ∨
      event = .peer (cursor + index * stride + 16) := by
  induction entries generalizing cursor with
  | nil => simp [search] at observed
  | cons entry entries ih =>
    have later (h : event ∈ (search peer excluded (cursor + stride) entries).2) :
        ∃ index < (entry :: entries).length,
          event = .phase (cursor + index * stride + 4) ∨
          event = .peer (cursor + index * stride + 16) := by
      obtain ⟨i, bound, atField⟩ := ih (cursor + stride) h
      exact ⟨i + 1, by simp only [List.length_cons]; omega,
        by simpa [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using atField⟩
    have phase (h : event = .phase (cursor + 4)) :
        ∃ index < (entry :: entries).length,
          event = .phase (cursor + index * stride + 4) ∨
          event = .peer (cursor + index * stride + 16) :=
      ⟨0, by simp, .inl (by simpa using h)⟩
    have peerField (h : event = .peer (cursor + 16)) :
        ∃ index < (entry :: entries).length,
          event = .phase (cursor + index * stride + 4) ∨
          event = .peer (cursor + index * stride + 16) :=
      ⟨0, by simp, .inr (by simpa using h)⟩
    simp only [search] at observed
    split at observed
    · exact later observed
    · split at observed
      · simp only [List.mem_cons] at observed
        exact observed.elim phase later
      · split at observed
        · simp only [List.mem_cons] at observed
          exact observed.elim phase (fun tail => tail.elim peerField later)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at observed
          exact observed.elim phase peerField

theorem search_within_state {state extent table : Nat} {entries : List Entry}
    (g : Geometry state extent table entries.length) {peer : BitVec 64} {excluded : Nat}
    {event : Read} (observed : event ∈ (search peer excluded table entries).2) :
    event.region.1 + event.region.2 ≤ extent ∧
    state + event.region.1 + event.region.2 < 2^64 := by
  obtain ⟨i, bound, atField⟩ := search_regions peer excluded table entries observed
  obtain ⟨_, _, inState, inAddress⟩ := record_bounds g bound
  rcases atField with rfl | rfl <;> simp only [Read.region] <;> omega

end Libp2p.PeerOther
