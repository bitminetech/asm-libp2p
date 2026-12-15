import Requirements.IdxDel
import Proofs.IdxAddReduction

namespace Libp2p.IdxDel

variable {q : Request}

theorem Valid.positive (v : Valid q) : 0 < q.slots := Nat.lt_of_lt_of_le (by decide) v.lower

theorem home_lt (v : Valid q) (e : Entry) : home q e < q.slots := Nat.mod_lt _ v.positive

theorem pos_lt (v : Valid q) (i : Nat) : pos q i < q.slots := Nat.mod_lt _ v.positive

theorem pos_zero (v : Valid q) : pos q 0 = home q q.target :=
  Nat.mod_eq_of_lt (home_lt v _)

theorem pos_formula (v : Valid q) {i : Nat} (h : i < q.slots) :
    pos q i = if home q q.target + i < q.slots then home q q.target + i
      else home q q.target + i - q.slots := by
  have := home_lt v q.target
  unfold pos
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pos_next (v : Valid q) (i : Nat) :
    pos q (i+1) = if pos q i+1 < q.slots then pos q i+1 else 0 := by
  have lt := pos_lt v i
  have step : pos q (i+1) = (pos q i + 1) % q.slots := by
    rw [pos, pos, ← Nat.add_assoc, Nat.mod_add_mod]
  rw [step]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show pos q i + 1 = q.slots by omega, Nat.mod_self]

theorem positions_distinct (v : Valid q) {i j : Nat} (before : i < j) (inside : j < q.slots) :
    pos q i ≠ pos q j := by
  rw [pos_formula v (by omega : i < q.slots), pos_formula v inside]
  split <;> split <;> omega

theorem probe_order {n h j x : Nat} (hh : h < n) (hj : j < n) (hx : x < n) (ne : h ≠ j) :
    crosses n h j x = true ↔
      (if h ≤ j then x ≤ h ∨ j < x else x ≤ h ∧ j < x) := by
  simp only [crosses, decide_eq_true_eq, distance]
  split <;> split <;> split <;> omega

theorem crosses_pos (v : Valid q) {i j : Nat} (before : i < j) (inside : j < q.slots)
    (e : Entry) :
    crosses q.slots (pos q i) (pos q j) (home q e) = true ↔
      (if pos q i ≤ pos q j then home q e ≤ pos q i ∨ pos q j < home q e
       else home q e ≤ pos q i ∧ pos q j < home q e) :=
  probe_order (pos_lt v _) (pos_lt v _) (home_lt v _) (positions_distinct v before inside)

theorem reduce_home (v : Valid q) (e : Entry) :
    IdxAdd.reduce q.slots (Hash.digest (bytes e)) 0 64 = home q e :=
  IdxAdd.reduce_hash _ v.positive

theorem value_extend (v : Valid q) {e : Entry} (he : e ∈ q.target :: q.entries) :
    (value e).setWidth 64 = word (e.index + 1) := by
  have hi := (v.bounds e he).1
  have := v.upper
  apply BitVec.eq_of_toNat_eq
  simp [value, word, BitVec.toNat_setWidth]
  omega

theorem value_nonzero (v : Valid q) {e : Entry} (he : e ∈ q.target :: q.entries) :
    value e ≠ 0 := by
  have hi := (v.bounds e he).1
  have := v.upper
  intro eq
  have z := congrArg BitVec.toNat eq
  simp [value] at z
  omega

theorem missing {M : Type} (store : M → Word → Cell → M) (p : Word) (m : M)
    (absent : ∀ e ∈ q.entries, e.index ≠ q.target.index) : reference q store p m = m := by
  suffices go : ∀ (xs : List Entry) (i : Nat), (∀ e ∈ xs, e.index ≠ q.target.index) →
      erase q store p i m xs = m from go _ 0 absent
  intro xs
  induction xs with
  | nil => intros; rfl
  | cons e es ih =>
    intro i h
    rw [erase, if_neg (h e (by simp))]
    exact ih _ (fun a ha => h a (by simp [ha]))

end Libp2p.IdxDel
