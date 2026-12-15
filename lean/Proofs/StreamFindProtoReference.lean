import Reference.StreamFindProto

namespace Libp2p.StreamFindProto

@[simp] theorem name_length (q : Request) : (name q).length = q.count := by
  simp [name]

@[simp] theorem entry_length (e : Entry) : e.name.length = e.length := by
  simp [Entry.name]

theorem lookup_eq (q : Request) (i : Nat) (es : List Entry) :
    lookup q i es = (((es.map Entry.name).findIdx? (· == name q)).map
      (fun j => BitVec.ofNat 64 (i+j))).getD sentinel := by
  induction es generalizing i with
  | nil => simp [lookup]
  | cons e rest ih =>
    by_cases h : e.name = name q
    · simp [lookup, h, List.findIdx?_cons]
    · simp only [lookup, ih, List.map_cons, List.findIdx?_cons,
        beq_iff_eq, h, ↓reduceIte, Option.map_map]
      congr 2
      funext j
      simp [Nat.add_assoc,Nat.add_comm 1]

theorem outcome (q : Request) : Outcome q := by
  simpa [Outcome, reference] using lookup_eq q 0 q.entries

theorem record_next (state : Word) (q : Request) (i : Nat) :
    record state q (i+1) = record state q i + 136#64 := by
  simp [record,Nat.add_mul,← Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem count_eq (q : Request) :
    BitVec.ofNat 64 (q.skip + q.count + 1) - BitVec.ofNat 64 q.skip - 1#64 =
      BitVec.ofNat 64 q.count := by
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 q.skip), BitVec.add_sub_cancel, BitVec.add_sub_cancel]

theorem count_bound {q : Request} (v : Valid q) : q.skip + q.count + 1 ≤ 136 :=
  v.payload ▸ q.fits

theorem length_bound {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.entries) :
    e.length ≤ 128 := (v.rows e h).1 ▸ e.fits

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

end Libp2p.StreamFindProto
