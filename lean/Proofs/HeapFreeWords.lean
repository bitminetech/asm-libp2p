import Proofs.HeapFreeFields

namespace Libp2p.HeapFree
set_option maxHeartbeats 1200000
variable {q : Request} {b : Block} {r : Chain}


theorem exactWord {n : Nat} (h : n < 2^64) : (word n).toNat = n := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem apartWords (v : Valid q) {i j : Nat} (si : Slot q i) (sj : Slot q j) (ne : i ≠ j)
    (base : Word) {x y : Nat} (hx : x < 8) (hy : y < 8) :
    base+word i+word x ≠ base+word j+word y := by
  have := v.extent
  unfold Slot at si sj
  rw [BitVec.add_assoc,BitVec.add_assoc,ne_eq,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add]
  intro eq
  have he := congrArg BitVec.toNat eq
  rw [exactWord (by omega),exactWord (by omega)] at he
  omega

theorem notNil (v : Valid q) {x : Nat} (hdr : Header q x) : word x ≠ nilLink := by
  have := capacity v
  unfold Header at hdr
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [exactWord (by omega)] at h
  change x = 18446744073709551615 at h
  omega

theorem offsetNonzero (v : Valid q) (h : b.InHeap q) : word (q.start + b.pos + 16) ≠ 0 := by
  have e := v.extent
  unfold Request.extent at e
  obtain ⟨_,lim⟩ := h.2.2.2.2
  intro eq
  have p := congrArg BitVec.toNat eq
  rw [exactWord (by omega)] at p
  change q.start+b.pos+16 = 0 at p
  omega

theorem position (x y : Nat) : word (x+y+16) - word x - 16 = word y := by
  unfold word
  rw [BitVec.ofNat_add,BitVec.ofNat_add]
  bv_omega

theorem width (k : Nat) : (1#64 <<< k) = word (2^k) := by
  apply BitVec.eq_of_toNat_eq
  simp [word,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

theorem timesEight (k : Nat) : (word k <<< (3 : Nat)) = word (8*k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod,Nat.mul_comm k]

theorem remaining {x y : Nat} (le : y ≤ x) : word x - word y = word (x-y) := by
  conv => lhs; arg 1; rw [←Nat.sub_add_cancel le]
  unfold word
  rw [BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem isTop (v : Valid q) (h : b.InHeap q) :
    word b.size = word q.capacity ↔ b.order = q.top := by
  constructor
  · intro eq
    have := capacity v
    have bound := h.2.2.2.1
    have e := congrArg BitVec.toNat eq
    rw [exactWord (by omega),exactWord (by omega)] at e
    exact Nat.le_antisymm h.2.1 (Nat.le_of_not_gt fun lt =>
      (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt)) e)
  · intro eq
    simp only [Block.size,Request.capacity,eq]

theorem parentWidth (b : Block) : word b.size + word b.size = word b.parent.size := by
  rw [←BitVec.ofNat_add]
  simp [Block.size,Block.parent,Nat.pow_succ,Nat.mul_two]

theorem parentHead (b : Block) : word (head b.order) + 8 = word (head b.parent.order) := by
  have h : head b.parent.order = head b.order + 8 := by simp [Block.parent,head,Nat.mul_add,Nat.add_assoc]
  unfold word
  rw [h,BitVec.ofNat_add]
  rfl

theorem parentPos (v : Valid q) (h : b.InHeap q) (l : Header q b.buddy) :
    (if (word b.buddy).toNat < (word b.pos).toNat then word b.buddy else word b.pos) =
      word b.parent.pos := by
  have := capacity v
  have lim := h.2.2.2.1
  unfold Header at l
  rw [exactWord (by omega),exactWord (by omega)]
  change _ = word (min b.pos b.buddy)
  split <;> rename_i e
  · rw [Nat.min_eq_right (by omega)]
  rw [Nat.min_eq_left (by omega)]

variable {M : Type} {store : M → Word → Word → M} {read : M → Word → Word}
    {base : Word} {m : M}

def SeparateWords (q : Request) (base : Word) (read : M → Word → Word)
    (store : M → Word → Word → M) :=
  ∀ m i j x, Slot q i → Slot q j → i ≠ j →
    read (store m (base+word i) x) (base+word j) = read m (base+word j)

theorem startFields (v : Valid q) (law : SeparateWords q base read store)
    (h : Layout q r) (a : Holds (read m) base (fields q r)) (x : Word) :
    Holds (read (store m (base+word usage) x)) base (fields q r) := by
  intro y hy
  have sy := fieldSlots v h _ hy
  exact (law _ _ _ _ (fixed v (by decide) (by decide)) sy.1 (Ne.symm sy.2)).trans (a _ hy)

theorem afterJoin (v : Valid q) (law : SeparateWords q base read store)
    (h : Layout q (.join b r)) (a : Holds (read m) base (fields q (.join b r))) :
    Holds (read (applyEdits store base m (unlink q b))) base (fields q r) :=
  holdAfter law a.append.2 (unlinkSlots v h.1 h.2.1)
    (fun _ hy => (fieldSlots v h.2.2.2 _ hy).1) h.2.2.1

end Libp2p.HeapFree
