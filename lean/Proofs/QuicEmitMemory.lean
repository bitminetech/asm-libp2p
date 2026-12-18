import Requirements.QuicEmitMemory

namespace Libp2p.QuicEmit

variable {M : Type} {R : M → M → Prop} {m n : M} {a : Addresses}
    {read : M → Word → BitVec 8} {write : M → Word → BitVec 8 → M}
    {store : M → Word → Word → M}

theorem copy_congr (wb : ∀ {x y}, R x y → ∀ p v, R (write x p v) (write y p v))
    (h : R m n) (src dst : Word) (size : Nat) (f g : Word → BitVec 8)
    (eq : ∀ i < size, f (src + word i) = g (src + word i)) :
    R (ChunkTake.copy f write src dst m size) (ChunkTake.copy g write src dst n size) := by
  induction size generalizing src dst m n with
  | zero => exact h
  | succ k ih =>
    rw [ChunkTake.copy,ChunkTake.copy]
    have first : f src = g src := by simpa [word] using eq 0 (by omega)
    rw [first]
    apply ih (wb h _ _)
    intro i hi
    simpa only [word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_one] using
      eq (1+i) (by omega)

theorem heap_congr (ww : ∀ {x y}, R x y → ∀ p v, R (store x p v) (store y p v))
    (h : R m n) (p : Word) (edits : List HeapFree.Edit) :
    R (HeapFree.applyEdits store p m edits) (HeapFree.applyEdits store p n edits) := by
  unfold HeapFree.applyEdits
  induction edits generalizing m n with
  | nil => exact h
  | cons e rest ih => exact ih (ww h _ _)

theorem consume_congr (wb : ∀ {x y}, R x y → ∀ p v, R (write x p v) (write y p v))
    (ww : ∀ {x y}, R x y → ∀ p v, R (store x p v) (store y p v))
    (h : R m n) (p args dst : Word) (t : ChunkTake.Request)
    (f g : Word → BitVec 8)
    (eq : ∀ i < (ChunkTake.count t).toNat,
      f (ChunkTake.source p t + word i) = g (ChunkTake.source p t + word i))
    (marshal : M → M) (stack : ∀ {x y}, R x y → R x (marshal y)) :
    R (ChunkTake.reference f write store id p args dst t m)
      (ChunkTake.reference g write store marshal p args dst t n) := by
  have payloadEq := copy_congr wb h (ChunkTake.source p t) (ChunkTake.dest dst t)
    (ChunkTake.count t).toNat f g eq
  unfold ChunkTake.reference ChunkTake.advance
  split
  · apply heap_congr ww
    apply stack
    unfold ChunkTake.detach
    split
    · exact ww (ww (ww (ww (ww payloadEq _ _) _ _) _ _) _ _) _ _
    · exact ww (ww (ww (ww payloadEq _ _) _ _) _ _) _ _
  · exact ww (ww (ww payloadEq _ _) _ _) _ _

theorem publish_congr (w : Writer M)
    (ww : ∀ {x y}, R x y → ∀ p v, R (w.store x p v) (w.store y p v))
    (h : R m n) (p : Word) (r : QEvent.Reservation) :
    R (publish w p r m) (publish w p r n) :=
  ww (ww (ww (ww h _ _) _ _) _ _) _ _

theorem ready_of_write {q : Request} {s : Cursor} {h : Chunk} {rest : List Chunk}
    (r : Ready q s) (hd : s.queue = h::rest) :
    s.head = h.heap.offset ∧ s.head ≠ -1 ∧ ChunkTake.Valid (take q s h) := by
  have cur : s.head = h.heap.offset := by rw [Cursor.head,hd]; rfl
  exact ⟨cur,cur.symm ▸ (r.queue h rest hd).1,(r.queue h rest hd).2.2⟩

end Libp2p.QuicEmit
