import Proofs.StreamResetFields

namespace Libp2p.StreamReset

variable {q : Request} {p : Word} {h : Node} {xs : List Node} {M : Type}
variable {read : M → Word → Word} {store : M → Word → Word → M} {m n : M}

def view (p : Word) (read : M → Word → Word) (m : M) : View := fun i => read m (p+word i)

structure Laws (q : Request) (p : Word) (read : M → Word → Word) (store : M → Word → Word → M) : Prop where
  apart : HeapFree.SeparateWords q.heap p read store
  same : ∀ m i x, HeapFree.Slot q.heap i → read (store m (p+word i) x) (p+word i) = x

theorem Laws.step (l : Laws q p read store) {w : View} (a : Matches q w (view p read m))
    (e : HeapFree.Edit) (se : HeapFree.Slot q.heap e.1) :
    Matches q (update w e) (view p read (store m (p+word e.1) e.2)) := by
  intro i si
  by_cases eq : i = e.1
  · subst i
    simp [update,view,l.same _ _ _ se]
  rw [update, if_neg eq]
  exact (a i si).trans (l.apart m e.1 i e.2 se si (Ne.symm eq)).symm

theorem Laws.fold (l : Laws q p read store) {w : View} (a : Matches q w (view p read m))
    (es : List HeapFree.Edit) (slots : ∀ e ∈ es, HeapFree.Slot q.heap e.1) :
    Matches q (es.foldl update w) (view p read (HeapFree.applyEdits store p m es)) := by
  induction es generalizing w m with
  | nil => exact a
  | cons e es ih =>
    exact ih (l.step a e (slots _ List.mem_cons_self)) (fun j hj => slots j (List.mem_cons_of_mem _ hj))

theorem Laws.fields (l : Laws q p read store) (v : Valid q) (a : AtHead q p (h::xs) (read m))
    (eq : ∀ i, HeapFree.Slot q.heap i →
      read n (p+word i) = read (store m (record p q+88) (head xs)) (p+word i)) :
    HeapFree.Holds (read n) p (HeapFree.inputFields h) := by
  rw [←frontAddr] at eq
  have mem := a.1 h List.mem_cons_self
  intro x hx
  have sx := mem.slot (HeapFree.totalSlots mem.valid x hx)
  rw [eq _ sx,l.apart _ _ _ _ (keptSlot v) sx (Ne.symm (mem.apart v hx))]
  exact a.2.2.2.2.1 x hx

theorem keptFold (kept : Nat) (w : View) (es : List HeapFree.Edit) (away : ∀ e ∈ es, e.1 ≠ kept) :
    es.foldl update w kept = w kept := by
  induction es generalizing w with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun j hj => away j (List.mem_cons_of_mem _ hj)), update,
      if_neg (Ne.symm (away e List.mem_cons_self))]

theorem Laws.tail (l : Laws q p read store) (v : Valid q) (a : AtHead q p (h::xs) (read m))
    (eq : ∀ i, HeapFree.Slot q.heap i →
      read n (p+word i) = read (store m (record p q+88) (head xs)) (p+word i)) :
    AtHead q p xs (read (HeapFree.expected store p h n)) := by
  rw [←frontAddr] at eq
  have mem := a.1 h List.mem_cons_self
  have tail : Belongs q xs := fun j hj => a.1 j (List.mem_cons_of_mem _ hj)
  have start := l.step (m:=m) (w:=view p read m) (fun _ _ => rfl) (front q,head xs) (keptSlot v)
  have saved : Matches q (update (view p read m) (front q,head xs)) (view p read n) :=
    fun i si => (start i si).trans (eq i si).symm
  have after := l.fold saved (HeapFree.reference h)
    (fun e he => mem.slot ((HeapFree.outcome mem.valid).2.2 e he))
  refine ⟨tail,?_,?_,Ready.transfer tail after a.2.2.2.2.2⟩
  · rw [←frontAddr]
    refine (after _ (keptSlot v)).symm.trans ?_
    rw [keptFold _ _ _ (fun x hx => (mem.away v x hx).1)]
    simp [update]
  · rw [←flagAddr]
    refine (after _ (flagSlot v)).symm.trans ?_
    rw [keptFold _ _ _ (fun x hx => (mem.away v x hx).2)]
    have ne : flagIndex q ≠ front q := by unfold flagIndex front; omega
    simp only [update,if_neg ne,view,flagAddr]
    exact a.2.2.1

end Libp2p.StreamReset
