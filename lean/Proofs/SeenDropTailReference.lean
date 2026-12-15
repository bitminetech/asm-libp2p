import Proofs.IdxDelBounds
import Proofs.IdxFindReference
import Requirements.SeenDropTail

namespace Libp2p.SeenDropTail

theorem countFacts {q : Request} (v : Valid q) (nz : q.used ≠ 0) :
    word q.used ≠ 0 ∧ word q.used - 1 = word (q.used-1) := by
  have top := v.upper
  have le := v.used
  unfold SeenArgs.maxCapacity at top
  constructor
  · intro eq
    have := congrArg BitVec.toNat eq
    simp [word] at this
    omega
  · have h : q.used = q.used-1+1 := by omega
    conv => lhs; lhs; rw [h]
    simp [word,BitVec.ofNat_add]
    bv_omega

theorem oldest_eq {q : Request} (v : Valid q) (nz : q.used ≠ 0) :
    q.del.target.index = (if q.head < q.used then q.head + q.capacity else q.head) - q.used := by
  rw [v.target nz, oldest, SeenTail.wrap_once v.lower]
  have := v.used
  split <;> split <;> omega

theorem stored {f g : Word → BitVec 8} {a : Word} {xs : IdxFind.Bytes}
    (h : IdxFind.Stored f a xs)
    (agree : ∀ j < xs.length, g (a + word j) = f (a + word j)) :
    IdxFind.Stored g a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := h
    constructor
    · have := agree 0 (by simp)
      simpa [word,first] using this
    · apply ih tail
      intro j hj
      simpa only [word,Nat.add_comm j,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_one] using
        agree (j+1) (by simpa)

open IdxDel (row cell pos recordSize Entry DataAt TableAt EntryAt)

theorem data_transport {q : IdxDel.Request} (v : IdxDel.Valid q)
    {r r' : Word → Word} {g g' : Word → Cell} {f f' : Word → BitVec 8} {i a t : Word}
    (data : DataAt r g f i a t q)
    (header : ∀ j < 3, r' (a + word (j*8)) = r (a + word (j*8)))
    (cells : ∀ j < q.slots, g' (cell i j) = g (cell i j))
    (rows : ∀ e ∈ q.target :: q.entries, r' (row t q e) = r (row t q e))
    (names : ∀ e ∈ q.target :: q.entries, ∀ j < 32,
      f' (row t q e + 8 + word j) = f (row t q e + 8 + word j)) :
    DataAt r' g' f' i a t q := by
  have entry (e : Entry) (mem : e ∈ q.target :: q.entries) (h : EntryAt r f t q e) :
      EntryAt r' f' t q e := by
    refine ⟨(rows e mem).trans h.1,stored h.2 ?_⟩
    intro j hj
    rw [IdxFind.entry_length] at hj
    exact names e mem j (Nat.lt_of_lt_of_le hj (IdxDel.row_fits v mem).2)
  obtain ⟨x,y,z,first,tail⟩ := data
  have table (xs : List Entry) (n : Nat) (included : ∀ e ∈ xs, e ∈ q.entries)
      (h : TableAt r g f i t q n xs) : TableAt r' g' f' i t q n xs := by
    induction xs generalizing n with
    | nil => exact (cells _ (IdxDel.pos_lt v n)).trans h
    | cons e es ih =>
      exact ⟨(cells _ (IdxDel.pos_lt v n)).trans h.1,
        entry _ (List.mem_cons_of_mem _ (included e (by simp))) h.2.1,
        ih _ (fun a ha => included a (List.mem_cons_of_mem _ ha)) h.2.2⟩
  exact ⟨by simpa [word,x] using header 0 (by decide),
    (header 1 (by decide)).trans y,(header 2 (by decide)).trans z,
    entry _ (by simp) first, table _ _ (fun _ h => h) tail⟩

end Libp2p.SeenDropTail
