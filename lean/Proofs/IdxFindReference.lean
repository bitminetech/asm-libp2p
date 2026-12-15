import Reference.IdxFind

namespace Libp2p.IdxFind

@[simp] theorem name_length (q : Request) : (name q).length = q.count := by
  simp [name,payload]

@[simp] theorem entry_length (e : Entry) : e.name.length = e.length := by
  simp [Entry.name]

theorem outcome (q : Request) : Outcome q := by
  unfold Outcome reference
  induction q.entries with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.name = name q
    · simp [lookup, h]
    · simp [lookup, h, ih]

theorem count_bound {q : Request} (v : Valid q) : q.count ≤ 32 := by
  exact v.payload ▸ q.fits

theorem length_bound {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.entries) :
    e.length ≤ 32 := by have a := e.fits; rw [(v.rows e h).1] at a; exact a

theorem position_bound {q : Request} (v : Valid q) (i : Nat) : pos q i < q.slots :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) v.limit)

theorem initial (q : Request) : pos q 0 = home q := by simp [pos,home]

theorem step_pos {q : Request} (v : Valid q) (i : Nat) :
    pos q (i+1) = if pos q i + 1 = q.slots then 0 else pos q i + 1 := by
  have bound := position_bound v i
  have h : pos q (i+1) = (pos q i + 1) % q.slots := by
    unfold pos
    rw [← Nat.add_assoc,Nat.mod_add_mod]
  rw [h]
  split
  · rename_i e; rw [e,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem row_at {q : Request} {i : Nat} {e : Entry} {es : List Entry}
    (h : q.entries.drop i = e :: es) : row q i = e.index := by
  have a := congrArg List.head? h
  simp only [List.head?_drop, List.head?_cons] at a
  simp [row,a]

theorem entry_small {q : Request} {e : Entry} (v : Valid q) (h : e ∈ q.entries) :
    e.index < 16777216 := by have := (v.rows e h).2; have := v.slots; omega

theorem cell_word {n : Nat} (hn : n < 16777216) :
    (BitVec.ofNat 32 (n+1)).setWidth 64 = BitVec.ofNat 64 n + 1 ∧
    BitVec.ofNat 64 n + 1 ≠ 0 := by
  have w : (BitVec.ofNat 32 (n+1)).setWidth 64 = BitVec.ofNat 64 (n+1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n+1 < 2^32 by omega)]
  rw [w,BitVec.ofNat_add]
  constructor
  · rfl
  · intro h
    have e := congrArg BitVec.toNat h
    change (n % 2^64 + 1) % 2^64 = 0 at e
    omega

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

end Libp2p.IdxFind
