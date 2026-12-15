import Reference.TopicFind

namespace Libp2p.TopicFind

@[simp] theorem name_length (q : Request) : (name q).length = q.count := by
  simp [name,tag,Request.count,Nat.add_comm]

@[simp] theorem entry_length (e : Entry) : e.name.length = e.length := by
  unfold Entry.name Entry.length
  split <;> simp [tag,Nat.add_comm]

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
    record state q (i+1) = record state q i + 456#64 := by
  simp [record,Nat.add_mul,← Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem count_eq (q : Request) :
    BitVec.ofNat 64 q.raw + 8#64 = BitVec.ofNat 64 q.count := by
  simp [Request.count,BitVec.ofNat_add]

theorem width_eq (e : Entry) :
    (BitVec.ofNat 64 e.raw + 8#64) * (if e.used then 1#64 else 0#64) =
      BitVec.ofNat 64 e.length := by
  unfold Entry.length
  split <;> simp [BitVec.ofNat_add]

theorem count_bound {q : Request} (v : Valid q) : q.count ≤ 264 := by
  have h := q.fits
  rw [v.payload] at h
  unfold Request.count
  omega

theorem length_bound {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.entries) :
    e.length ≤ 264 := by
  have bound := e.fits
  rw [v.rows e h] at bound
  unfold Entry.length
  split <;> omega

theorem eq_word {i j : Nat} (hi : i ≤ 4096) (hj : j ≤ 4096) :
    BitVec.ofNat 64 i = BitVec.ofNat 64 j ↔ i = j := by
  constructor
  · intro h
    have val := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega)] at val
    exact val
  · rintro rfl
    rfl

end Libp2p.TopicFind
