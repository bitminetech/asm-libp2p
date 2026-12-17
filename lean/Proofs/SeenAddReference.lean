import Requirements.SeenAdd
import Proofs.IdxDelReference

namespace Libp2p.SeenAdd

theorem Valid.header {q : Request} (h : Valid q) : 2008 ≤ q.extent := by
  have low : 2008 ≤ q.entries := h.layout.entriesAfterHeader
  have idx : q.index = q.entries + q.capacity * 96 := h.layout.indexStart
  have fits : q.index + 2*q.capacity*4 ≤ q.extent := h.layout.indexFits
  omega

theorem Valid.fullTest {q : Request} (h : Valid q) :
    (word q.capacity).toNat ≤ (word q.used).toNat ↔ full q := by
  have bound : q.capacity ≤ 16777216 := h.layout.countBound
  have used := h.used
  simp only [word,BitVec.toNat_ofNat,full]
  omega

theorem Valid.wrapTest {q : Request} (h : Valid q) :
    (word q.capacity).toNat ≤ (word q.head+1).toNat ↔ wraps q := by
  have bound : q.capacity ≤ 16777216 := h.layout.countBound
  have head := h.head
  change q.capacity % 2^64 ≤ (q.head % 2^64 + 1) % 2^64 ↔ q.head + 1 = q.capacity
  omega

theorem Valid.ring {q : Request} (h : Valid q) :
    nextHead q < q.capacity ∧ remaining q + 1 = min (q.used+1) q.capacity ∧
    (full q → SeenDropTail.oldest (dropRequest q) = q.head) := by
  have used := h.used
  have head := h.head
  have pos := h.layout.nonempty
  simp only [remaining,nextHead,wraps,full,SeenDropTail.oldest,dropRequest]
  refine ⟨by split <;> omega,by split <;> omega,fun he => ?_⟩
  rw [he,Nat.add_sub_cancel,Nat.mod_eq_of_lt head]

theorem Valid.indexFit {q : Request} (h : Valid q) :
    2008 ≤ q.index ∧ q.index + 4*(2*q.capacity) ≤ q.extent := by
  have low : 2008 ≤ q.entries := h.layout.entriesAfterHeader
  have idx : q.index = q.entries + q.capacity * 96 := h.layout.indexStart
  have fits : q.index + 2*q.capacity*4 ≤ q.extent := h.layout.indexFits
  omega

theorem Valid.rowFit {q : Request} (h : Valid q) :
    2008 ≤ q.head*96 + q.entries ∧ q.head*96 + q.entries + 96 ≤ q.extent := by
  have low : 2008 ≤ q.entries := h.layout.entriesAfterHeader
  have idx : q.index = q.entries + q.capacity * 96 := h.layout.indexStart
  have bound := h.indexFit
  have head := h.head
  omega

theorem rowOffset (p : Word) (q : Request) :
    row p q = p + word (q.head * 96 + q.entries) := by
  simp only [row,word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rfl

theorem erasePreserves {M : Type} {q : Request} (v : Valid q) (f : full q)
    (store : M → Word → Cell → M) (p : Word) (P : M → Prop)
    (step : ∀ m, P m → ∀ i < 2*q.capacity, ∀ z, P (store m (IdxDel.cell p i) z))
    {m : M} (ok : P m) : P (IdxDel.reference q.deletion store p m) := by
  obtain ⟨valid,del⟩ := v.remove f
  have slots : q.deletion.slots = 2*q.capacity := valid.slots
  have rep (i k : Nat) (xs : List IdxDel.Entry) (o : M) (hk : k < q.deletion.slots)
      (ho : P o) : P (IdxDel.repair q.deletion store p i k o xs) := by
    induction xs generalizing i k o with
    | nil => exact step o ho k (slots ▸ hk) 0
    | cons x xs ih =>
      rw [IdxDel.repair]
      split
      · exact ih _ _ _ (IdxDel.pos_lt del i) (step _ ho k (slots ▸ hk) _)
      · exact ih _ _ _ hk ho
  have erase (i : Nat) (xs : List IdxDel.Entry) : P (IdxDel.erase q.deletion store p i m xs) := by
    induction xs generalizing i with
    | nil => exact ok
    | cons x xs ih =>
      rw [IdxDel.erase]
      split
      · exact rep _ _ _ _ (IdxDel.pos_lt del i) ok
      · exact ih _
  exact erase 0 _

end Libp2p.SeenAdd
