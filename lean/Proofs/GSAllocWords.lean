import Proofs.GSAllocReference
import Proofs.HeapFreeWords

namespace Libp2p.GSAlloc
set_option maxHeartbeats 1200000
variable {q : Request} {k t pos : Nat}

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


theorem fixedSlot (v : Valid q) {i : Nat} (align : i%8 = 0) (hi : i+8 ≤ 1992) : Slot q i := by
  have := v.start
  unfold Slot Request.extent
  omega

theorem usageSlot (v : Valid q) : Slot q 1976 := fixedSlot v rfl (by decide)
theorem offSlot (v : Valid q) : Slot q 1464 := fixedSlot v rfl (by decide)
theorem sizeSlot (v : Valid q) : Slot q 1472 := fixedSlot v rfl (by decide)
theorem headSlot (v : Valid q) (hi : k ≤ q.top) : Slot q (head k) := by
  have := v.upper
  unfold head HeapFree.head
  apply fixedSlot v <;> omega

theorem headBelow (v : Valid q) (hi : k ≤ q.top) : head k < 1976 := by
  have := v.upper
  unfold head HeapFree.head
  omega

theorem minimum (lo : 6 ≤ k) : 64 ≤ 2^k := Nat.pow_le_pow_right (n:=2) (by decide) lo

theorem header (b : Block q k pos) : Header q pos := by
  obtain ⟨lo,_,a,h⟩ := b
  have := minimum lo
  exact ⟨a,by omega⟩

theorem blockSlots (v : Valid q) (b : Block q k pos) :
    Slot q (q.start+pos) ∧ Slot q (q.start+pos+8) ∧ Slot q (q.start+pos+16) ∧ 1992 ≤ q.start+pos := by
  obtain ⟨a,h⟩ := header b
  have := v.start
  have := v.aligned
  unfold Slot Request.extent
  omega

theorem chunkSlots (v : Valid q) (b : Block q k pos) :
    Slot q (q.start+pos+16) ∧ Slot q (q.start+pos+24) ∧ Slot q (q.start+pos+32) ∧ 1992 ≤ q.start+pos := by
  obtain ⟨lo,_,a,h⟩ := b
  have := minimum lo
  have := v.start
  have := v.aligned
  unfold Slot Request.extent
  omega

theorem upperBlock (block : Block q (k+1) pos) (lo : 6 ≤ k) : Block q k (pos+2^k) := by
  obtain ⟨_,top,align,bound⟩ := block
  rw [Nat.pow_succ] at bound
  have h : 8 ∣ 2^k := Nat.pow_dvd_pow 2 (show 3 ≤ k by omega)
  have := Nat.mod_eq_zero_of_dvd h
  exact ⟨lo,by omega,by omega,by omega⟩

theorem nextWidth (k : Nat) : word (2^k) + word (2^k) = word (2^(k+1)) :=
  HeapFree.parentWidth ⟨0,k⟩
theorem nextHead (k : Nat) : word (head k) + 8 = word (head (k+1)) :=
  HeapFree.parentHead ⟨0,k⟩
theorem prevHead (k : Nat) : word (head (k+1)) - 8 = word (head k) := by
  rw [←nextHead,BitVec.add_sub_cancel]

theorem sizeExact (hi : k ≤ 41) : (word (2^k)).toNat = 2^k := by
  have h : 2^k ≤ 2^41 := Nat.pow_le_pow_right (by decide) hi
  exact exactWord (by omega)

theorem shrink (hi : k+1 ≤ 41) : word (2^(k+1)) >>> (1:Nat) = word (2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,sizeExact hi,sizeExact (by omega),Nat.shiftRight_eq_div_pow,Nat.pow_succ]
  omega

theorem widthsNe (lt : t < k) (hi : k ≤ 41) : word (2^k) ≠ word (2^t) := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [sizeExact hi,sizeExact (by omega)] at h
  exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) lt) h.symm

theorem atCapacity (v : Valid q) (hi : k ≤ q.top) :
    (word (2^k)).toNat ≤ (word q.capacity).toNat := by
  have := v.upper
  unfold Request.capacity
  rw [sizeExact (by omega),sizeExact (by omega)]
  exact Nat.pow_le_pow_right (by decide) hi

theorem pastCapacity (v : Valid q) :
    (word q.capacity).toNat < (word (2^(q.top+1))).toNat := by
  have := v.upper
  unfold Request.capacity
  rw [sizeExact (by omega),sizeExact (by omega)]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem fitsBit (v : Valid q) (lo : 6 ≤ k) (hi : k ≤ q.top) :
    (word q.bytes).toNat ≤ (word (2^k)-40).toNat ↔ fits q k := by
  have := minimum lo
  have h : 2^k ≤ q.capacity := Nat.pow_le_pow_right (by decide) hi
  have := capacity v
  change (word q.bytes).toNat ≤ (word (2^k)-word 40).toNat ↔ _
  rw [exactWord v.request,HeapFree.remaining (by omega),exactWord (by omega)]
  unfold fits
  omega

end Libp2p.GSAlloc
