import Proofs.HeapFreeMetadata
import Requirements.McPut
import Proofs.IdxDelReference

namespace Libp2p.McPut

theorem Valid.indexFit {q : Request} (h : Valid q) :
    2008 ≤ q.index ∧ q.index + 4*(2*q.capacity) ≤ q.extent := by
  have low : 2008 ≤ q.entries := h.layout.entriesAfterHeader
  have idx := h.layout.indexStart
  have fits : q.index + 2*q.capacity*4 ≤ q.heap.start := h.layout.indexFits
  have ext := h.heapExtent
  unfold HeapFree.Request.extent at ext
  omega

theorem Valid.header {q : Request} (h : Valid q) : 2008 ≤ q.extent := by
  have := h.indexFit
  omega

theorem Valid.fullTest {q : Request} (h : Valid q) :
    (word q.capacity).toNat ≤ (word q.used).toNat ↔ full q := by
  have bound : q.capacity ≤ 1048576 := h.layout.countBound
  have used := h.used
  simp only [word,BitVec.toNat_ofNat,full]
  omega

theorem Valid.wrapTest {q : Request} (h : Valid q) :
    (word q.capacity).toNat ≤ (word q.head+1).toNat ↔ wraps q := by
  have bound : q.capacity ≤ 1048576 := h.layout.countBound
  have head := h.head
  change q.capacity % 2^64 ≤ (q.head % 2^64 + 1) % 2^64 ↔ q.head + 1 = q.capacity
  omega

theorem Valid.ring {q : Request} (h : Valid q) :
    nextHead q < q.capacity ∧ remaining q + 1 = min (q.used+1) q.capacity ∧
    (full q → McTail.tailIndex q.capacity q.head q.used = q.head) := by
  have used := h.used
  have head := h.head
  have pos := h.layout.nonempty
  simp only [remaining,nextHead,wraps,full,McTail.tailIndex]
  refine ⟨by split <;> omega,by split <;> omega,fun he => ?_⟩
  rw [he,Nat.add_sub_cancel,Nat.mod_eq_of_lt head]

theorem Valid.rowFit {q : Request} (h : Valid q) :
    2008 ≤ position q ∧ position q + stride q ≤ q.index ∧ q.index ≤ q.extent := by
  have low : 2008 ≤ q.entries := h.layout.entriesAfterHeader
  have idx := h.layout.indexStart
  have bound := h.indexFit
  have head := Nat.mul_le_mul_right (stride q) h.head
  rw [Nat.succ_mul] at head
  unfold position
  omega

theorem Valid.cursorNe {q : Request} (h : Valid q) (a : Word) {i : Nat} (hi : i < q.tx) :
    cursor a q (i+1) ≠ row a q + word (stride q) ↔ i+1 < q.tx := by
  have := h.words
  unfold cursor stride word
  bv_omega

theorem advanceCursor (a : Word) (q : Request) (i : Nat) :
    cursor a q i + 8 = cursor a q (i+1) := by
  unfold cursor word
  rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,BitVec.ofNat_add (x := 80 + 8*i),BitVec.add_assoc]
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





theorem victim {q : Request} (v : Valid q) (f : full q) :
    McDropTail.row (dropRequest q) = position q := by
  have live : (dropRequest q).used ≠ 0 := by
    change q.used ≠ 0
    have := v.layout.nonempty
    unfold full at f
    omega
  have sel : q.deletion.target.index = McTail.tailIndex q.capacity q.head q.used :=
    (v.remove f).1.selected live
  change q.entries + q.deletion.target.index * q.deletion.stride = _
  rw [sel,v.ring.2.2 f,v.deletionStride f]
  rfl

set_option maxHeartbeats 1400000 in
theorem heapFit {q : Request} (v : Valid q) (f : full q) :
    ∀ x ∈ HeapFree.reference q.heap, 1560 ≤ x.1 ∧ x.1+8 ≤ q.extent := by
  have valid : HeapFree.Valid q.heap := (v.remove f).1.heap
  have lo := valid.start
  have edit (r : HeapFree.Chain) : ∀ x ∈ HeapFree.edits q.heap r, 1560 ≤ x.1 := by
    induction r with
    | stop b =>
      cases h : q.heap.first b.order <;>
        simp [HeapFree.edits,HeapFree.insert,HeapFree.head,h] <;> omega
    | join b rest ih =>
      intro x hx
      rw [HeapFree.edits,List.mem_append] at hx
      rcases hx with hx|hx
      · cases ha : q.heap.prev b.buddy <;> cases hb : q.heap.next b.buddy <;>
          simp [HeapFree.unlink,ha,hb] at hx <;>
          (rcases hx with rfl|hx) <;> (try rcases hx with rfl|rfl) <;> (try subst x) <;> simp [HeapFree.head] <;> omega
      exact ih x hx
  intro x hx
  refine ⟨?_,v.heapExtent.symm ▸ ((HeapFree.outcome valid).2.2 x hx).2⟩
  cases h : q.heap.block with
  | none => simp [HeapFree.reference,h] at hx
  | some b =>
    simp only [HeapFree.reference,h,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact (by decide : 1560 ≤ 1976)
    exact edit _ _ hx

theorem heapPreserves {M : Type} {q : Request} (v : Valid q) (f : full q)
    (write : M → Word → Word → M) (p : Word) (P : M → Prop)
    (step : ∀ m, P m → ∀ i, 1560 ≤ i → i+8 ≤ q.extent → ∀ z, P (write m (p + word i) z))
    {m : M} (ok : P m) : P (HeapFree.expected write p q.heap m) := by
  suffices ∀ xs : List HeapFree.Edit, (∀ x ∈ xs, 1560 ≤ x.1 ∧ x.1+8 ≤ q.extent) →
      P (HeapFree.applyEdits write p m xs) from this _ (heapFit v f)
  intro xs
  induction xs generalizing m with
  | nil => exact fun _ => ok
  | cons x xs ih =>
    intro h
    have g := h x (by simp)
    exact ih (step _ ok x.1 g.1 g.2 x.2) (fun y hy => h y (by simp [hy]))

end Libp2p.McPut
