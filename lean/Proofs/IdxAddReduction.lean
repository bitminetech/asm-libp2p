import Reference.IdxAdd

namespace Libp2p.IdxAdd

abbrev HashWord := BitVec 64

def incoming (x : HashWord) (r : Nat) := x.toNat / 2^63 + 2*r

def reduceStep (slots : Nat) (x : HashWord) (r : Nat) : Nat :=
  let v := incoming x r
  if slots ≤ v then v - slots else v

/-- Fold the high bits of x into a partial remainder, one bit per round. -/
def reduce (slots : Nat) (x : HashWord) (r : Nat) : Nat → Nat
  | 0 => r
  | n + 1 => reduce slots (x+x) (reduceStep slots x r) n

theorem incoming_lt {slots : Nat} (x : HashWord) {r : Nat} (bound : r < slots) :
    incoming x r < 2 * slots := by
  have h := x.isLt
  unfold incoming
  omega

theorem reduced_lt {slots : Nat} (x : HashWord) {r : Nat} (bound : r < slots) :
    reduceStep slots x r < slots := by
  have v := incoming_lt x bound
  simp only [reduceStep]
  split <;> omega

theorem incoming_word (x : HashWord) (r : Nat) :
    (x >>> (63 : Nat)) + (BitVec.ofNat 64 r <<< (1 : Nat)) = BitVec.ofNat 64 (incoming x r) := by
  rw [incoming, BitVec.ofNat_add, BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 2, BitVec.ofNat_mul]
  have hi : x >>> (63 : Nat) = BitVec.ofNat 64 (x.toNat / 2^63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
  rw [hi]
  rfl

theorem reduce_word {slots : Nat} (x : HashWord) {r : Nat} (bound : r < slots) (fits : slots ≤ 33554432) :
    let v := BitVec.ofNat 64 (incoming x r)
    let n := BitVec.ofNat 64 slots
    (if n.toNat ≤ v.toNat then v - n else v) = BitVec.ofNat 64 (reduceStep slots x r) := by
  have small := incoming_lt x bound
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show slots < 2^64 by omega),
    Nat.mod_eq_of_lt (show incoming x r < 2^64 by omega), reduceStep]
  split
  · rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel (by assumption)]
  · rfl

private theorem round_value {slots : Nat} (x : HashWord) {r : Nat} (bound : r < slots) :
    reduceStep slots x r * 2^64 + (x+x).toNat =
      (2 * (r * 2^64 + x.toNat)) % (slots * 2^64) := by
  have xs := x.isLt
  have ys := (x+x).isLt
  have lt := reduced_lt x bound
  have small : reduceStep slots x r * 2^64 + (x+x).toNat < slots * 2^64 := by omega
  have eq : 2 * (r * 2^64 + x.toNat) = incoming x r * 2^64 + (x+x).toNat := by
    rw [BitVec.toNat_add]
    unfold incoming
    omega
  rw [eq]
  by_cases h : slots ≤ incoming x r
  · rw [Nat.mod_eq_sub_mod (by omega)]
    have rem : incoming x r * 2^64 + (x+x).toNat - slots * 2^64 =
        reduceStep slots x r * 2^64 + (x+x).toNat := by
      simp only [reduceStep, if_pos h]
      omega
    rw [rem, Nat.mod_eq_of_lt small]
  · simp only [reduceStep, if_neg h] at small ⊢
    exact (Nat.mod_eq_of_lt small).symm

private theorem reduce_spec {slots : Nat} (n : Nat) (x : HashWord) {r : Nat} (bound : r < slots) :
    ∃ low < 2^64, reduce slots x r n * 2^64 + low =
      (2^n * (r * 2^64 + x.toNat)) % (slots * 2^64) := by
  induction n generalizing x r with
  | zero =>
    have xs := x.isLt
    refine ⟨x.toNat, xs, ?_⟩
    rw [reduce, Nat.pow_zero, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
  | succ n ih =>
    obtain ⟨y, hy, eq⟩ := ih (x+x) (reduced_lt x bound)
    refine ⟨y, hy, ?_⟩
    rw [reduce, eq, round_value x bound, Nat.mul_mod_mod, Nat.pow_succ _ n, Nat.mul_assoc]

theorem reduce_hash {slots : Nat} (x : HashWord) (pos : 0 < slots) :
    reduce slots x 0 64 = x.toNat % slots := by
  obtain ⟨low, small, eq⟩ := reduce_spec 64 x pos
  rw [Nat.zero_mul, Nat.zero_add, Nat.mul_comm (2^64) x.toNat, Nat.mul_mod_mul_right] at eq
  omega

end Libp2p.IdxAdd
