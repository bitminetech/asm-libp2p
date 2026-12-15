import Proofs.IdxFindAccess
import Proofs.SeenFindReference

namespace Libp2p.SeenFind
open IdxFind

def AtByte (p : Word) (n : Nat) (a : Word) := ∃ j : Fin n, a = p + BitVec.ofNat 64 j.val

theorem subrange {base : Word} {cap n : Nat} (k : Nat) (fit : k+n ≤ cap) {p : Word}
    (h : AtByte (base + BitVec.ofNat 64 k) n p) : AtByte base cap p := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨⟨k+j.val,by omega⟩,by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem store_transport {f g : Word → BitVec 8} {p : Word} {bs : Bytes}
    (same : ∀ a, AtByte p bs.length a → g a = f a)
    (h : Stored f p bs) : Stored g p bs := by
  induction bs generalizing p with
  | nil => trivial
  | cons a bs ih =>
    refine ⟨(same _ ⟨⟨0,by simp⟩,by simp⟩).trans h.1,ih ?_ h.2⟩
    exact fun _ ha => same _ (subrange 1 (by simp [Nat.add_comm]) ha)

theorem data_transport {f g : Word → Word} {d e : Word → BitVec 32} {u w : Word → BitVec 8}
    {state query : Word} {q : Request} (v : IdxFind.Valid q)
    (h : DataAt f d u state query q)
    (P : Word → Prop)
    (clear : ∀ a, AtByte state q.extent a ∨ AtByte query 80 a → ¬ P a)
    (r64 : ∀ a, (∀ x, AtByte a 8 x → ¬ P x) → g a = f a)
    (r32 : ∀ a, (∀ x, AtByte a 4 x → ¬ P x) → e a = d a)
    (r8 : ∀ a, ¬ P a → w a = u a) :
    DataAt g e w state query q := by
  have head (k : Nat) (lim : k ≤ 40) :
      g (query + BitVec.ofNat 64 k) = f (query + BitVec.ofNat 64 k) :=
    r64 _ (fun x hx => clear x (.inr (subrange k (by omega) hx)))
  obtain ⟨h0,h1,h2,h3,h4,h5,buf,rows⟩ := h
  refine ⟨(by simpa using head 0 (by decide) |>.trans (by simpa using h0)),
    (head 8 (by decide)).trans h1,(head 16 (by decide)).trans h2,
    (head 24 (by decide)).trans h3,(head 32 (by decide)).trans h4,
    (head 40 (by decide)).trans h5,store_transport ?_ buf,?_⟩
  · exact fun a ha => r8 a (clear a (.inr (subrange 48 (by rw [name_length]; have := count_bound v; omega) ha)))
  have slot (i : Nat) : e (cell state q i) = d (cell state q i) :=
    r32 _ (fun x hx => clear x (.inl (subrange _ (cell_bound v i) hx)))
  suffices ∀ i (xs : List Entry), i+xs.length = q.entries.length → (∀ a ∈ xs, a ∈ q.entries) →
      TableAt f d u state q i xs → TableAt g e w state q i xs from
    this 0 q.entries (by simp) (fun _ ha => ha) rows
  intro i xs
  induction xs generalizing i with
  | nil => exact fun _ _ h => (slot i).trans h
  | cons a xs ih =>
    intro size mem hin
    simp only [List.length_cons] at size
    have cap := record_bound v (show i < q.entries.length by omega)
    have len := length_bound v (mem a (by simp))
    have recEq : g (record state q i) = f (record state q i) :=
      r64 _ (fun x hx => clear x (.inl (subrange (q.table + row q i * q.stride) (by omega) hx)))
    refine ⟨(slot i).trans hin.1,recEq.trans hin.2.1,store_transport ?_ hin.2.2.1,
      ih (i+1) (by omega) (fun _ ha => mem _ (List.mem_cons_of_mem _ ha)) hin.2.2.2⟩
    intro x hx
    exact r8 x (clear x (.inl (subrange (q.table + row q i * q.stride) cap
      (subrange 8 (by rw [entry_length]; omega) hx))))

end Libp2p.SeenFind
