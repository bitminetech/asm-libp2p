import Reference.StreamIsProposal

namespace Libp2p.StreamIsProposal

@[simp] theorem name_length (q : Request) : (name q).length = q.count := by
  simp [name]

@[simp] theorem entry_length (e : Entry) : e.name.length = e.length := by
  simp [Entry.name]

theorem outcome (q : Request) : Outcome q := by
  by_cases h : q.entry.name = name q
  · have len := congrArg List.length h
    simp only [entry_length, name_length] at len
    simp [Outcome, reference, h, len]
  · simp [Outcome, reference, h]

theorem count_eq (q : Request) :
    BitVec.ofNat 64 (q.skip + q.count + 1) - BitVec.ofNat 64 q.skip - 1#64 =
      BitVec.ofNat 64 q.count := by
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 q.skip), BitVec.add_sub_cancel, BitVec.add_sub_cancel]

theorem count_bound {q : Request} (v : Valid q) : q.skip + q.count + 1 ≤ 136 :=
  v.payload ▸ q.fits

theorem length_bound {q : Request} (v : Valid q) :
    q.entry.length ≤ 128 := by
  have := v.capacity
  have := q.entry.fits
  omega

theorem eq_word {i j : Nat} (hi : i ≤ 136) (hj : j ≤ 136) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have val := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at val
    exact val
  · rintro rfl
    rfl

end Libp2p.StreamIsProposal
