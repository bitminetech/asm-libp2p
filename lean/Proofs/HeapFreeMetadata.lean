import Requirements.HeapFree

namespace Libp2p.HeapFree
set_option maxHeartbeats 1200000
variable {q : Request} {b : Block} {r : Chain}

theorem capacity (v : Valid q) : q.capacity ≤ 2^40 := by
  exact Nat.pow_le_pow_right (by decide) v.upper

theorem stateSize (v : Valid q) : 1984 ≤ q.extent :=
  Nat.le_trans v.start (Nat.le_add_right _ _)

theorem fixed (v : Valid q) {i : Nat} (align : i%8 = 0) (lim : i+8 ≤ 1984) : Slot q i :=
  ⟨align,Nat.le_trans lim (stateSize v)⟩

theorem slotHead (v : Valid q) (h : b.InHeap q) : Slot q (head b.order) := by
  have := Nat.le_trans h.2.1 v.upper
  unfold head
  apply fixed v <;> omega

theorem slotBlock (v : Valid q) {x : Nat} (h : Header q x) (j : Nat) (a : j%8 = 0) (l : j ≤ 16) :
    Slot q (q.start+x+j) := by
  have := v.aligned
  unfold Slot Request.extent
  unfold Header at h
  constructor <;> omega

theorem slotTag (v : Valid q) {x : Nat} (h : Header q x) : Slot q (q.start+x) :=
  slotBlock v h 0 (by decide) (by decide)

theorem inside {x k : Nat} (f : Free q k x) : Header q x := f.1.2.2.2.2

theorem unlinkSlots (v : Valid q) (h : b.InHeap q) (l : Linked q b.order b.buddy) :
    ∀ e ∈ unlink q b, Slot q e.1 := by
  intro e he
  obtain ⟨free,prev,next,_⟩ := l
  rcases List.mem_append.mp he with left|right
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at left
    rcases left with rfl|rfl
    · exact slotTag v (inside free)
    cases hp : q.prev b.buddy with
    | none => exact slotHead v h
    | some p =>
      rw [hp] at prev
      exact slotBlock v (inside prev.1) 8 (by decide) (by decide)
  · cases hn : q.next b.buddy with
    | none => simp [hn] at right
    | some n =>
      rw [hn] at next
      simp [hn] at right
      subst e
      exact slotBlock v (inside next.1) 16 (by decide) (by decide)

theorem insertSlots (v : Valid q) (h : Layout q (.stop b)) :
    ∀ e ∈ insert q b, Slot q e.1 := by
  intro e he
  have hdr := h.1.2.2.2.2
  rcases List.mem_append.mp he with left|right
  · rcases List.mem_append.mp left with xs|old
    · simp at xs
      rcases xs with rfl|rfl|rfl
      · exact slotTag v hdr
      · exact slotBlock v hdr 8 (by decide) (by decide)
      · exact slotBlock v hdr 16 (by decide) (by decide)
    · cases eq : q.first b.order with
      | none => simp [eq] at old
      | some x =>
        simp [eq] at old
        subst e
        exact slotBlock v (inside (h.2.2 x eq).1) 16 (by decide) (by decide)
  · simp at right
    subst e
    exact slotHead v h.1

theorem editSlots (v : Valid q) (h : Layout q r) : ∀ x ∈ edits q r, Slot q x.1 := by
  induction r with
  | stop => exact insertSlots v h
  | join b rest ih =>
    intro x hx
    rcases List.mem_append.mp hx with a|a
    · exact unlinkSlots v h.1 h.2.1 x a
    exact ih h.2.2.2 x a

theorem collected (q : Request) (b : Block) (n : Nat) (h : q.top ≤ n+b.order) :
    Maximal q b (collect q b n) := by
  induction n generalizing b with
  | zero =>
    rw [collect]
    exact .stop (fun e => by have := e.1; omega)
  | succ n ih =>
    rw [collect]
    split
    · rename_i free
      exact .join free (ih _ (by simp only [Block.parent];omega))
    · exact .stop (by assumption)

theorem maximal (q : Request) (b : Block) : Maximal q b (chain q b) := collected _ _ _ (by omega)

theorem last (q : Request) (r : Chain) :
    (edits q r).getLast? = some (head r.result.order,word r.result.pos) := by
  induction r with
  | stop b => cases h : q.first b.order <;> simp [edits,insert,Chain.result,h]
  | join b rest ih => simp [edits,Chain.result,List.getLast?_append,ih]

theorem maximalResult (h : Maximal q b r) (a : Layout q r) :
    r.depth+b.order = r.result.order ∧ r.result.InHeap q ∧ ¬ eligible q r.result := by
  induction h with
  | stop closed => exact ⟨Nat.zero_add _,a.1,closed⟩
  | join free parent ih =>
    obtain ⟨eq,inside,stop⟩ := ih a.2.2.2
    refine ⟨?_,inside,stop⟩
    simp only [Chain.depth,Chain.result,Block.parent] at *
    omega

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨fun empty => by rw [reference,empty],?_,?_⟩
  · intro b has
    have m := maximal q b
    obtain ⟨depth,valid,stop⟩ := maximalResult m (v.layout b has)
    refine ⟨m,depth,valid,stop,?_,?_⟩
    · simp [reference,has]
    simp only [reference,has]
    have l := last q (chain q b)
    cases eq : edits q (chain q b) with
    | nil => simp [eq] at l
    | cons x xs => simpa [eq] using l
  · intro x hx
    cases has : q.block with
    | none => simp [reference,has] at hx
    | some b =>
      simp only [reference,has,List.mem_cons] at hx
      rcases hx with rfl|h
      · exact fixed v (i := usage) (by decide) (by decide)
      exact editSlots v (v.layout b has) _ h

end Libp2p.HeapFree
