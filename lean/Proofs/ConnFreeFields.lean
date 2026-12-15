import Proofs.HeapFreeWords
import Requirements.ConnFree

namespace Libp2p.ConnFree

private theorem limits {h : HeapFree.Request} {r : HeapFree.Chain}
    (v : HeapFree.Valid h) (layout : HeapFree.Layout h r) :
    ∀ x ∈ HeapFree.fields h r, (x.1 + 8 ≤ 1984 ∧ 1592 ≤ x.1) ∨ h.start ≤ x.1 := by
  have := v.start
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

variable {q : Request}

theorem apart (v : Valid q) {x : HeapFree.Edit} (h : x ∈ HeapFree.inputFields q.heap) :
    x.1 + 8 ≤ q.slot ∨ q.slot + 1680 ≤ x.1 := by
  have l := v.lower
  have r := v.limit
  cases eq : q.heap.block with
  | none => simp [HeapFree.inputFields,eq] at h
  | some b =>
    simp only [HeapFree.inputFields,eq] at h
    rcases List.mem_append.mp h with hd|tl
    · simp [HeapFree.headerFields] at hd
      rcases hd with rfl|rfl|rfl|rfl <;> simp only [HeapFree.usage] <;> omega
    have := limits v.heap (v.heap.layout _ eq) x tl
    omega

theorem countSlot (v : Valid q) : HeapFree.Slot q.heap 1584 :=
  HeapFree.fixed v.heap (by decide) (by decide)

theorem countApart (v : Valid q) {x : HeapFree.Edit} (h : x ∈ HeapFree.inputFields q.heap) :
    x.1 ≠ 1584 := by
  have := v.heap.start
  cases eq : q.heap.block with
  | none => simp [HeapFree.inputFields,eq] at h
  | some b =>
    simp only [HeapFree.inputFields,eq] at h
    rcases List.mem_append.mp h with hd|tl
    · simp [HeapFree.headerFields] at hd
      rcases hd with rfl|rfl|rfl|rfl <;> simp only [HeapFree.usage] <;> omega
    have := limits v.heap (v.heap.layout _ eq) x tl
    omega

theorem debitWord (v : Valid q) : word q.live - 1#64 = word (q.live-1) :=
  HeapFree.remaining v.positive

theorem fieldApart (v : Valid q) {x : HeapFree.Edit} (h : x ∈ HeapFree.inputFields q.heap)
    (p : Word) {i j : Nat} (hi : i < 8) (hj : j < 1680) :
    p + word x.1 + word i ≠ record p q + word j := by
  have := apart v h
  have a := v.heap.extent
  have b := (HeapFree.totalSlots v.heap x h).2
  have c := v.limit
  unfold HeapFree.Request.extent at a b
  unfold record word
  rw [BitVec.add_assoc,BitVec.add_assoc,ne_eq,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add]
  intro eq
  have he := congrArg BitVec.toNat eq
  rw [HeapFree.exactWord (by omega),HeapFree.exactWord (by omega)] at he
  omega

theorem dataSlot (v : Valid q) : HeapFree.Slot q.heap (q.slot+128) := by
  have := v.limit
  have := v.aligned
  unfold HeapFree.Slot HeapFree.Request.extent
  omega

theorem dataAddr (p : Word) (q : Request) : p + word (q.slot+128) = record p q + 128 := by
  unfold record word HeapFree.word
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rfl

end Libp2p.ConnFree
