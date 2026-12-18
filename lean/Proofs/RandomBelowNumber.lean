import Reference.RandomBlock

namespace Libp2p.RandomBelow
open RandomBlock

/-- After processing the high bits, k low bits remain to enter the divider. -/
def pending (x : Word) (k : Nat) := x <<< (64-k)
def residue (x n : Word) (k : Nat) := (x >>> k) % n
def incoming (x r : Word) : Word := r + r + (x >>> 63)
def reduce (v n : Word) := if v < n then v else v - n

theorem pending_next (x : Word) {k : Nat} (h : k < 64) :
    pending x (k+1) + pending x (k+1) = pending x k := by
  conv => rhs; unfold pending; rw [show 64-k = 64-(k+1)+1 by omega,BitVec.shiftLeft_add,
    BitVec.shiftLeft_eq_mul_twoPow _ 1]
  exact BitVec.mul_two.symm

theorem high_bit (x : Word) {k : Nat} (h : k < 64) :
    pending x (k+1) >>> 63 = (x >>> k) &&& 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pending,BitVec.getLsbD_and,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_one]
  by_cases e : i = 0
  · subst i
    rw [BitVec.getLsbD_shiftLeft, show 63+0-(64-(k+1)) = k by omega]
    simp only [decide_true, show ¬63+0 < 64-(k+1) by omega, decide_false, Bool.not_false, Bool.and_true]
    rw [show decide (0 < 64) = true from rfl,Bool.and_true]
    rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [e]

theorem reduce_nat (v n : Word) (h : v.toNat < 2 * n.toNat) :
    (reduce v n).toNat = v.toNat % n.toNat := by
  unfold reduce
  split
  next lt => exact (Nat.mod_eq_of_lt (BitVec.lt_def.mp lt)).symm
  next ge =>
    have hn := Nat.le_of_not_gt (mt BitVec.lt_def.mpr ge)
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hn),Nat.mod_eq_sub_mod hn,
      Nat.mod_eq_of_lt (show v.toNat - n.toNat < n.toNat by omega)]

theorem reduce_next (x n : Word) (pos : 0 < n.toNat) {k : Nat} (h : k < 64) :
    reduce (incoming (pending x (k+1)) (residue x n (k+1))) n = residue x n k := by
  let a := (x >>> k).toNat
  let b := (x >>> (k+1)).toNat
  have half : b = a / 2 := by
    dsimp only [a,b]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow _ 1]
  have small : a < 2^64 := BitVec.isLt _
  have rem := Nat.mod_le b n.toNat
  have lt := Nat.mod_lt b pos
  have fit : b % n.toNat + b % n.toNat + a % 2 < 2^64 := by omega
  have twice : b % n.toNat + b % n.toNat + a % 2 < 2 * n.toNat := by omega
  have value : (incoming (pending x (k+1)) (residue x n (k+1))).toNat =
      b % n.toNat + b % n.toNat + a % 2 := by
    rw [incoming, high_bit _ h, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_and,
      BitVec.toNat_one (w := 64) (by decide), Nat.and_one_is_mod, residue, BitVec.toNat_umod]
    change ( (b % n.toNat + b % n.toNat) % 2^64 + a % 2) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show b % n.toNat + b % n.toNat < 2^64 by omega),Nat.mod_eq_of_lt fit]
  apply BitVec.eq_of_toNat_eq
  rw [reduce_nat _ _ (value.symm ▸ twice), value,residue, BitVec.toNat_umod,
    ← Nat.two_mul, ← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod,
    show 2*b + a % 2 = a by omega]

theorem residue_start (x n : Word) : residue x n 64 = 0 := by
  rw [residue,BitVec.ushiftRight_eq_zero (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod,BitVec.toNat_zero,Nat.zero_mod]
  rfl

theorem residue_done (x n : Word) : residue x n 0 = x % n := by
  simp [residue]

end Libp2p.RandomBelow
