import Proofs.HeapFreeMetadata

namespace Libp2p.HeapFree
set_option maxHeartbeats 1200000
variable {q : Request} {b : Block} {r : Chain}

def Metadata (q : Request) (i : Nat) := Slot q i ∧ i ≠ usage

theorem headMeta (v : Valid q) (h : b.InHeap q) : Metadata q (head b.order) := by
  refine ⟨slotHead v h,?_⟩
  have bound := Nat.le_trans h.2.1 v.upper
  unfold usage head
  omega

theorem blockMeta (v : Valid q) {x : Nat} (h : Header q x) (j : Nat) (a : j%8 = 0) (l : j ≤ 16) :
    Metadata q (q.start+x+j) := by
  refine ⟨slotBlock v h j a l,?_⟩
  have := v.start
  unfold usage
  omega

theorem fieldSlots (v : Valid q) (h : Layout q r) : ∀ x ∈ fields q r, Metadata q x.1 := by
  induction r with
  | stop b =>
    intro x hx
    simp only [fields,stopFields] at hx
    rcases List.mem_append.mp hx with left|right
    · split at left
      · contradiction
      rename_i ne
      simp at left
      subst x
      exact blockMeta v (h.2.1 ne) 0 (by decide) (by decide)
    simp at right
    subst x
    exact headMeta v h.1
  | join b rest ih =>
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · have hdr := inside h.2.1.1
      simp [joinFields] at left
      rcases left with rfl|rfl|rfl
      · exact blockMeta v hdr 0 (by decide) (by decide)
      · exact blockMeta v hdr 8 (by decide) (by decide)
      · exact blockMeta v hdr 16 (by decide) (by decide)
    exact ih h.2.2.2 x right

theorem totalSlots (v : Valid q) : ∀ x ∈ inputFields q, Slot q x.1 := by
  intro x hx
  cases eq : q.block with
  | none => simp [inputFields,eq] at hx
  | some b =>
    simp only [inputFields,eq] at hx
    rcases List.mem_append.mp hx with left|right
    · simp [headerFields] at left
      rcases left with rfl|rfl|rfl|rfl
      · exact fixed v (i := 1464) (by decide) (by decide)
      · exact fixed v (i := 1472) (by decide) (by decide)
      · exact fixed v (i := usage) (by decide) (by decide)
      exact slotTag v (v.allocated _ eq).1.2.2.2.2
    exact (fieldSlots v (v.layout b eq) _ right).1

theorem stepsBound (h : Maximal q b r) (layout : Layout q r) (v : Valid q) : r.depth ≤ 34 := by
  have full := (maximalResult h layout)
  have least : 6 ≤ b.order := by cases h <;> exact layout.1.1
  have := Nat.le_trans full.2.1.2.1 v.upper
  omega

theorem editCount (q : Request) (r : Chain) : (edits q r).length ≤ 3*r.depth+5 := by
  induction r with
  | stop b =>
    cases eq : q.first b.order <;> simp [edits,insert,eq,Chain.depth]
  | join b rest ih =>
    cases eq : q.next b.buddy <;> simp [edits,unlink,eq,Chain.depth] <;> omega

theorem writeBound (v : Valid q) : (reference q).length ≤ 108 := by
  cases eq : q.block with
  | none => simp [reference,eq]
  | some b =>
    have := stepsBound (maximal q b) (v.layout _ eq) v
    have bound := editCount q (chain q b)
    simp only [reference,eq,List.length_cons]
    omega

variable {base : Word} {load : Word → Word} {xs ys : List Edit}

theorem Holds.append (h : Holds load base (xs ++ ys)) : Holds load base xs ∧ Holds load base ys :=
  ⟨fun _ a => h _ (List.mem_append_left _ a),fun _ a => h _ (List.mem_append_right _ a)⟩

theorem Holds.cons {k : Nat} {x : Word} (h : Holds load base ((k,x)::xs)) :
    load (base+word k) = x ∧ Holds load base xs :=
  ⟨h _ List.mem_cons_self,fun _ a => h _ (List.mem_cons_of_mem _ a)⟩

theorem holdAfter {M : Type} {store : M → Word → Word → M} {read : M → Word → Word}
    (law : ∀ m i j x, Slot q i → Slot q j → i ≠ j →
      read (store m (base+word i) x) (base+word j) = read m (base+word j))
    {m : M} (h : Holds (read m) base ys) (sx : ∀ x ∈ xs, Slot q x.1)
    (sy : ∀ x ∈ ys, Slot q x.1) (apart : Separate xs ys) :
    Holds (read (applyEdits store base m xs)) base ys := by
  induction xs generalizing m with
  | nil => exact h
  | cons x xs ih =>
    have head := sx x List.mem_cons_self
    refine ih (m := store m (base+word x.1) x.2) ?_
      (fun _ a => sx _ (List.mem_cons_of_mem _ a)) (fun _ a => apart _ (List.mem_cons_of_mem _ a))
    intro j hj
    exact (law _ _ _ _ head (sy j hj) (apart _ List.mem_cons_self _ hj)).trans (h j hj)

end Libp2p.HeapFree
