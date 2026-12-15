import Proofs.HeapFreeWords
import Requirements.StreamReset

namespace Libp2p.StreamReset

private theorem limits {h : HeapFree.Request} {r : HeapFree.Chain}
    (v : HeapFree.Valid h) (layout : HeapFree.Layout h r) :
    ∀ x ∈ HeapFree.fields h r, x.1 + 8 ≤ 1984 ∨ h.start ≤ x.1 := by
  induction r with
  | stop b =>
    intro x hx
    rcases List.mem_append.mp hx with l|l
    · split at l
      · contradiction
      simp at l
      subst x
      exact .inr (Nat.le_add_right ..)
    simp at l
    subst x
    have := Nat.le_trans layout.1.2.1 v.upper
    simp only [HeapFree.head]
    omega
  | join b rest ih =>
    intro x hx
    rcases List.mem_append.mp hx with l|l
    · simp [HeapFree.joinFields] at l
      rcases l with rfl|rfl|rfl <;> right <;> dsimp <;> omega
    exact ih layout.2.2.2 x l

variable {q : Request} {h : Node} {xs : List Node}

def flagIndex (q : Request) := q.slot + 24

theorem fieldSlot (v : Valid q) (i : Nat) (a : i % 8 = 0) (b : i ≤ 104) :
    HeapFree.Slot q.heap (q.slot+i) := by
  have := v.limit
  exact ⟨by rw [Nat.add_mod,a,v.aligned],by unfold HeapFree.Request.extent;omega⟩

theorem keptSlot (v : Valid q) : HeapFree.Slot q.heap (front q) := fieldSlot v 88 rfl (by decide)
theorem flagSlot (v : Valid q) : HeapFree.Slot q.heap (flagIndex q) := fieldSlot v 24 rfl (by decide)

theorem fieldAddr (p : Word) (q : Request) (i : Nat) :
    p+word (q.slot+i) = record p q + word i := by
  simp [record,word,HeapFree.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem frontAddr (p : Word) (q : Request) : p+word (front q) = record p q + 88 := fieldAddr p q 88
theorem flagAddr (p : Word) (q : Request) : p+word (flagIndex q) = record p q + 24 := fieldAddr p q 24

theorem Member.extent (a : Member q h) : h.extent = q.heap.extent := by
  simp [HeapFree.Request.extent, HeapFree.Request.capacity, a.start, a.top]

theorem Member.slot (a : Member q h) {i} (f : HeapFree.Slot h i) : HeapFree.Slot q.heap i :=
  ⟨f.1,a.extent ▸ f.2⟩

theorem Member.notEnd (a : Member q h) : h.offset ≠ -1 := by
  obtain ⟨b,eq⟩ := a.allocated
  have lim := a.valid.extent
  unfold HeapFree.Request.extent at lim
  have bound := (a.valid.allocated b eq).1.2.2.2.2.2
  intro he
  have same := congrArg BitVec.toNat he
  simp only [HeapFree.Request.offset,eq,Option.elim] at same
  rw [HeapFree.exactWord (by omega)] at same
  change _ = 18446744073709551615 at same
  omega

theorem Member.next (a : Member q h) : HeapFree.Slot q.heap (nextIndex h) := by
  obtain ⟨b,eq⟩ := a.allocated
  apply a.slot
  simpa [nextIndex,eq] using (HeapFree.blockMeta a.valid (a.valid.allocated b eq).1.2.2.2.2 16 rfl (by decide)).1

theorem Member.address (a : Member q h) (p : Word) :
    p + h.offset = p + word (nextIndex h) := by
  obtain ⟨b,eq⟩ := a.allocated
  simp [nextIndex,HeapFree.Request.offset,eq,word,HeapFree.word,BitVec.ofNat_add]

theorem outcome (v : Valid q) : Outcome q := by
  refine ⟨v.unique,fun h mem => ⟨(v.members h mem).notEnd,HeapFree.outcome (v.members h mem).valid⟩,?_,?_,?_⟩
  · have := Nat.le_trans v.capacity (HeapFree.capacity v.heap)
    omega
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases e : i = 5
    · subst i; simp [resetFlags]
    simp [resetFlags,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ofNat]
    rw [show (32 : Nat) = 2^5 from rfl,Nat.testBit_two_pow]
    simp [Ne.symm e]
  · apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases e : i = 7
    · subst i; simp [resetFlags]
    simp [resetFlags,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_ofNat]
    rw [show (128 : Nat) = 2^7 from rfl,Nat.testBit_two_pow]
    simp [Ne.symm e]

theorem Member.apart (a : Member q h) (v : Valid q) {x : HeapFree.Edit}
    (hx : x ∈ HeapFree.inputFields h) : x.1 ≠ front q := by
  have low := v.lower
  have l := v.limit
  rw [← a.start] at l
  obtain ⟨b,eq⟩ := a.allocated
  simp only [HeapFree.inputFields,eq] at hx
  rcases List.mem_append.mp hx with hd|tl
  · simp [HeapFree.headerFields] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> simp only [HeapFree.usage,front] <;> omega
  have := limits a.valid (a.valid.layout _ eq) x tl
  unfold front
  omega

private theorem away {r : HeapFree.Chain} (a : Member q h) (v : Valid q)
    (layout : HeapFree.Layout h r) : ∀ x ∈ HeapFree.edits h r, x.1 ≠ front q ∧ x.1 ≠ flagIndex q := by
  have low := v.lower
  have l := v.limit
  rw [← a.start] at l
  induction r with
  | stop b =>
    have bound := Nat.le_trans layout.1.2.1 a.valid.upper
    intro x hx
    cases e : h.first b.order <;> simp [HeapFree.edits,HeapFree.insert,e] at hx
    all_goals repeat' apply Or.elim hx <;> clear hx <;> intro hx
    all_goals subst x
    all_goals simp only [front,flagIndex,HeapFree.head] <;> omega
  | join b rest ih =>
    have bound := Nat.le_trans layout.1.2.1 a.valid.upper
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · cases e : h.prev b.buddy <;> cases f : h.next b.buddy <;>
        simp [HeapFree.unlink,e,f] at hx
      all_goals repeat' apply Or.elim hx <;> clear hx <;> intro hx
      all_goals subst x
      all_goals simp only [front,flagIndex,HeapFree.head] <;> omega
    exact ih layout.2.2.2 x hx

theorem Member.away (a : Member q h) (v : Valid q) :
    ∀ x ∈ HeapFree.reference h, x.1 ≠ front q ∧ x.1 ≠ flagIndex q := by
  obtain ⟨b,eq⟩ := a.allocated
  intro x hx
  simp only [HeapFree.reference,eq,List.mem_cons] at hx
  rcases hx with rfl|hx
  · have := v.lower; simp only [front,flagIndex,HeapFree.usage];omega
  exact StreamReset.away a v (a.valid.layout b eq) x hx

def Belongs (q : Request) (xs : List Node) := ∀ h ∈ xs, Member q h
def Matches (q : Request) (v w : View) := ∀ i, HeapFree.Slot q.heap i → v i = w i

theorem Matches.change {v w : View} (a : Matches q v w) (e : HeapFree.Edit) :
    Matches q (update v e) (update w e) := by
  intro i si
  simp only [update,a i si]

theorem Matches.fold {v w : View} (a : Matches q v w) (es : List HeapFree.Edit) :
    Matches q (es.foldl update v) (es.foldl update w) := by
  induction es generalizing v w with
  | nil => exact a
  | cons e es ih => exact ih (a.change e)

theorem Ready.transfer {v w : View} (a : Belongs q xs) (same : Matches q v w) (r : Ready q xs v) :
    Ready q xs w := by
  induction xs generalizing v w with
  | nil => trivial
  | cons h xs ih =>
    have m := a h List.mem_cons_self
    rw [Ready] at r ⊢
    refine ⟨(same _ m.next).symm.trans r.1,fun e he => ?_,?_⟩
    · exact (same _ (m.slot (HeapFree.totalSlots m.valid e he))).symm.trans (r.2.1 e he)
    exact ih (fun k hk => a k (List.mem_cons_of_mem _ hk)) ((same.change _).fold _) r.2.2

def AtHead (q : Request) (p : Word) (xs : List Node) (load : Word → Word) :=
  Belongs q xs ∧ load (record p q+88) = head xs ∧ load (record p q+24) = q.flags ∧ Ready q xs (fun i => load (p+word i))

theorem AtHead.transfer {p : Word} {load read : Word → Word}
    (v : Valid q) (a : AtHead q p xs load)
    (same : ∀ i, HeapFree.Slot q.heap i → read (p+word i) = load (p+word i)) :
    AtHead q p xs read :=
  ⟨a.1,by rw [←frontAddr,same _ (keptSlot v),frontAddr];exact a.2.1,
    by rw [←flagAddr,same _ (flagSlot v),flagAddr]; exact a.2.2.1,
    Ready.transfer a.1 (fun i hi => (same i hi).symm) a.2.2.2⟩

theorem AtHead.next {p : Word} {load : Word → Word} (a : AtHead q p (h::xs) load) :
    load (p+h.offset) = head xs := by
  rw [(a.1 h List.mem_cons_self).address]
  exact a.2.2.2.1

end Libp2p.StreamReset
