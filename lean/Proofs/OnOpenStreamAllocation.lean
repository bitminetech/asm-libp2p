import Proofs.OnOpenStreamWords

namespace Libp2p.OnOpenStream
open HeapAlloc (Block Slot)
variable {q : Request}
set_option maxHeartbeats 1200000

/-- Once the allocator writes its result, every remaining edit addresses
the state, including all splits and free-list maintenance. -/
def StateOnly (h : HeapAlloc.Request) (xs : List HeapAlloc.Edit) :=
  ∀ e ∈ xs, ∃ i, e.1 = some i ∧ Slot h i

theorem divideOnly {h : HeapAlloc.Request} (valid : HeapAlloc.Valid h)
    {k pos n : Nat} (low : 6 ≤ k) (block : Block h (k+n) pos) :
    StateOnly h ((HeapAlloc.divide k pos n).flatMap (HeapAlloc.edits h)) := by
  induction n with
  | zero =>
    have a := (HeapAlloc.blockSlots valid block).1
    simp only [StateOnly,HeapAlloc.divide,HeapAlloc.edits,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ⟨_,rfl,a⟩
    · exact ⟨_,rfl,HeapAlloc.usageSlot valid⟩
  | succ n ih =>
    have left := HeapAlloc.lowerBlock (k:=k+n) block (by omega)
    have right := HeapAlloc.upperBlock (k:=k+n) block (by omega)
    obtain ⟨a,b,d,_⟩ := HeapAlloc.blockSlots valid right
    simp only [StateOnly,HeapAlloc.divide,HeapAlloc.edits,List.flatMap_cons,List.cons_append,
      List.nil_append,List.mem_cons]
    rintro x (rfl|rfl|rfl|rfl|mem)
    · exact ⟨_,rfl,HeapAlloc.headSlot valid left.2.1⟩
    · exact ⟨_,rfl,a⟩
    · exact ⟨_,rfl,b⟩
    · exact ⟨_,rfl,d⟩
    · exact ih left x mem

theorem allocationPlan (v : HeapAlloc.Valid q.heap) :
    ∃ tail, HeapAlloc.reference q.heap = (none,allocation q)::tail ∧ StateOnly q.heap tail := by
  rcases HeapAlloc.outcome v with ⟨_,eq⟩|⟨k,pos,t,⟨lo,hi,_,first⟩,low,le,_,_,_,_,eq⟩
  · refine ⟨[],?_,fun _ h => False.elim (List.not_mem_nil h)⟩
    unfold allocation
    rw [eq]
    rfl
  · obtain ⟨block,_,rest⟩ := v.free k lo hi pos first
    have sub := divideOnly v (pos:=pos) (n:=k-t) low (by rw [Nat.add_sub_of_le le]; exact block)
    unfold allocation
    rw [eq]
    simp only [HeapAlloc.edits,List.cons_append,List.nil_append,List.head?_cons,
      Option.map_some,Option.getD_some]
    refine ⟨_,rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨_,rfl,HeapAlloc.headSlot v hi⟩
    rcases List.mem_append.mp hx with hx|hx
    · cases h : q.heap.next pos with
      | none => simp [h] at hx
      | some j =>
        simp [h] at hx
        subst x
        exact ⟨_,rfl,(HeapAlloc.blockSlots v (rest j h).1).2.2.1⟩
    · exact sub x hx

theorem allocationRead {M : Type} (v : HeapAlloc.Valid q.heap) (m : M) (p out : Word)
    (write : M → Word → Word → M) (read : M → Word → Word)
    (set : ∀ a x, read (write a out x) out = x)
    (away : ∀ a i, Slot q.heap i → ∀ x, read (write a (p+word i) x) out = read a out) :
    read (HeapAlloc.expected write p out q.heap m) out = allocation q := by
  have keep : ∀ (xs : List HeapAlloc.Edit), StateOnly q.heap xs → ∀ a,
      read (HeapAlloc.applyEdits write p out a xs) out = read a out := by
    intro xs
    induction xs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro h a
      obtain ⟨i,hi,slot⟩ := h x (.head _)
      have t := ih (fun e he => h e (.tail _ he))
      change read (HeapAlloc.applyEdits write p out
        (write a (x.1.elim out (fun j => p+word j)) x.2) xs) out = _
      rw [hi,t]
      exact away a i slot _
  obtain ⟨tail,eq,h⟩ := allocationPlan v
  unfold HeapAlloc.expected
  rw [eq]
  exact (keep tail h (write m out (allocation q))).trans (set m _)

end Libp2p.OnOpenStream
