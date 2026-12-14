import Models.PeerFind

namespace Libp2p.PeerFind

private def fromIndex (id : PeerID) (table first : Nat) (entries : List Entry) : Nat :=
  ((((entries.zipIdx first).map fun (entry, i) => (table + i * stride, entry)).filter
    (fun (_, entry) => qualifies id entry)).head?.map Prod.fst).getD 0

private theorem search_from_index (id : PeerID) (table first : Nat) (entries : List Entry) :
    (search id (table + first * stride) entries).1 = fromIndex id table first entries := by
  induction entries generalizing first with
  | nil => rfl
  | cons entry tail ih =>
    have shift : table + first * stride + stride = table + (first + 1) * stride := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have later := ih (first + 1)
    rw [← shift] at later
    by_cases found : qualifies id entry = true
    · simp [search, fromIndex, found]
    · simpa [search, fromIndex, List.zipIdx_cons, found] using later

theorem search_reference (id : PeerID) (table : Nat) (entries : List Entry) :
    (search id table entries).1 = reference id table entries := by
  simpa [fromIndex, reference, eligible] using search_from_index id table 0 entries

theorem search_step_bound (id : PeerID) (cursor : Nat) (entries : List Entry) :
    (search id cursor entries).2.length ≤ entries.length := by
  induction entries generalizing cursor with
  | nil => simp [search]
  | cons entry tail ih =>
    have bound := ih (cursor + stride)
    simp only [search, List.length_cons]
    split <;> simp <;> omega

theorem visit_has_slot {id : PeerID} {cursor : Nat} {entries : List Entry}
    {visit : Visit} (observed : visit ∈ (search id cursor entries).2) :
    ∃ i, ∃ h : i < entries.length,
      visit.offset = cursor + i * stride ∧
      visit.compare = ((entries[i]'h).occupancy != 0#32) := by
  induction entries generalizing cursor with
  | nil => simp [search] at observed
  | cons entry tail ih =>
    have head (hit : visit = ⟨cursor, entry.occupancy != 0#32⟩) :
        ∃ i, ∃ h : i < (entry :: tail).length,
          visit.offset = cursor + i * stride ∧
          visit.compare = (((entry :: tail)[i]'h).occupancy != 0#32) := by
      subst visit
      exact ⟨0, by simp, by simp, rfl⟩
    simp only [search] at observed
    split at observed
    · exact head (List.mem_singleton.mp observed)
    · rcases List.mem_cons.mp observed with hit | later
      · exact head hit
      · obtain ⟨i, bound, offset, compare⟩ := ih later
        refine ⟨i + 1, by simp only [List.length_cons]; omega, ?_, compare⟩
        simpa [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using offset

#print axioms search_reference
#print axioms visit_has_slot

end Libp2p.PeerFind
