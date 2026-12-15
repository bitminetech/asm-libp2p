import Proofs.IdxDelReference

namespace Libp2p.IdxDel

variable {q : Request} {index arg table : Word}

theorem row_fits (v : Valid q) {e : Entry} (he : e ∈ q.target :: q.entries) :
    e.index * q.stride + 40 ≤ recordSize q ∧ e.length ≤ 32 := by
  obtain ⟨idx,size⟩ := v.bounds e he
  have step := Nat.mul_le_mul_right q.stride idx
  rw [Nat.succ_mul] at step
  have stride := v.stride
  have len := e.fits
  unfold recordSize
  omega

theorem offset_value {p : Word} {n i : Nat}
    (span : p.toNat + n ≤ 2^64) (within : i < n) :
    (p + word i).toNat = p.toNat + i := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem cell_aligned (l : Layout q index arg table) {i : Nat} (hi : i < q.slots) :
    (cell index i).toNat % 4 = 0 := by
  rw [cell, offset_value l.2.2.2.1 (by omega)]
  have := l.1
  omega

theorem row_aligned (v : Valid q) (l : Layout q index arg table)
    {e : Entry} (he : e ∈ q.target :: q.entries) : (row table q e).toNat % 8 = 0 := by
  have bound := (row_fits v he).1
  rw [row,offset_value l.2.2.2.2.2 (by omega),Nat.add_mod,l.2.2.1,Nat.mul_mod,v.aligned]
  simp

theorem header_aligned (l : Layout q index arg table) {i : Nat} (hi : i < 3) :
    (arg + word (i*8)).toNat % 8 = 0 := by
  rw [offset_value l.2.2.2.2.1 (by omega)]
  have := l.2.1
  omega

theorem word_eq {i j : Nat} (hi : i ≤ 33554432) (hj : j ≤ 33554432) :
    word i = word j ↔ i = j := by
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    simp [word] at eq
    omega
  · exact congrArg _

theorem word_le {i j : Nat} (hi : i ≤ 33554432) (hj : j ≤ 33554432) :
    (word i).toNat ≤ (word j).toNat ↔ i ≤ j := by
  simp [word]
  omega

theorem cell_scale (i : Nat) : word i <<< (2 : Nat) = word (i*4) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,word,BitVec.ofNat_mul]
  rfl

theorem cell_sep (l : Layout q index arg table)
    {i j k m : Nat} (hi : i < q.slots) (hj : j < q.slots) (diff : i ≠ j)
    (hk : k < 4) (hm : m < 4) :
    cell index i + word k ≠ cell index j + word m := by
  intro h
  have eq := congrArg BitVec.toNat h
  simp only [cell] at eq
  have add (i j : Nat) : index + word (i*4) + word j = index + word (i*4+j) := by
    rw [BitVec.add_assoc,word,BitVec.ofNat_add]
  rw [add,add,offset_value l.2.2.2.1 (by omega),offset_value l.2.2.2.1 (by omega)] at eq
  omega

end Libp2p.IdxDel
