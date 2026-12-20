import Proofs.PeerScoreRISCV64Writeback
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open ScoreDelivery (magnitude nan less minimum)
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem magNat (x : Word) : (magnitude x).toNat = x.toNat % 2^63 := by
  rw [ScoreDelivery.magnitude,BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem nanEq (x : Word) : nan x = Decay.isNaN x := by
  change decide (2047 * 2^52 < (magnitude x).toNat) = _
  rw [magNat]
  unfold Decay.isNaN Decay.exponent Decay.fraction
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne]
  omega

theorem high (x : Word) :
    Sail.BitVec.extractLsb x 63 63 = if x.msb then 1#1 else 0#1 := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat >>> 63) % 2 = _
  rw [Nat.shiftRight_eq_div_pow,BitVec.msb_eq_decide]
  split <;> simp_all <;> omega

theorem mid (x : Word) :
    (Sail.BitVec.extractLsb x 62 52).toNat = x.toNat / 2^52 % 2048 := by
  change (x.toNat >>> 52) % 2048 = _
  rw [Nat.shiftRight_eq_div_pow]

theorem low (x : Word) :
    (Sail.BitVec.extractLsb x 51 0).toNat = x.toNat % 2^52 := by
  change (x.toNat >>> 0) % 2^52 = _
  rw [Nat.shiftRight_zero]

theorem sailNan (x : Word) : f_is_NaN_D x = nan x := by
  rw [nanEq]
  change ((Sail.BitVec.extractLsb x 62 52 == 2047#11) &&
    (Sail.BitVec.extractLsb x 51 0 != 0#52)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Decay.isNaN,Decay.exponent,Decay.fraction,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,ne_eq,← BitVec.toNat_inj,mid,low]
  rfl

theorem sailNeg (x : Word) : f_is_neg_zero_D x = (x.msb && ((magnitude x).toNat == 0)) := by
  change ((Sail.BitVec.extractLsb x 63 63 == 1#1) && ((Sail.BitVec.extractLsb x 62 52 == 0#11) &&
    (Sail.BitVec.extractLsb x 51 0 == 0#52))) = _
  rw [high,magNat]
  cases x.msb <;> simp [← BitVec.toNat_inj,mid,low] <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,beq_iff_eq,← BitVec.toNat_inj,mid,low,BitVec.toNat_ofNat] <;> omega

theorem sailPos (x : Word) : f_is_pos_zero_D x = (!x.msb && ((magnitude x).toNat == 0)) := by
  change ((Sail.BitVec.extractLsb x 63 63 == 0#1) && ((Sail.BitVec.extractLsb x 62 52 == 0#11) &&
    (Sail.BitVec.extractLsb x 51 0 == 0#52))) = _
  rw [high,magNat]
  cases x.msb <;> simp [← BitVec.toNat_inj,mid,low] <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true,beq_iff_eq,← BitVec.toNat_inj,mid,low,BitVec.toNat_ofNat] <;> omega

private theorem midEq (x y : Word) :
    ((Sail.BitVec.extractLsb x 62 52 == Sail.BitVec.extractLsb y 62 52) = true) ↔
      x.toNat / 2^52 % 2048 = y.toNat / 2^52 % 2048 := by
  rw [beq_iff_eq,← BitVec.toNat_inj,mid,mid]

theorem fleSame (a b : Word) (same : a.msb = b.msb) :
    (fle_D a b true).1 = (if a.msb then decide ((magnitude b).toNat ≤ (magnitude a).toNat)
      else decide ((magnitude a).toNat ≤ (magnitude b).toNat)) := by
  have le (n m : Nat) : Int.ofNat n ≤ Int.ofNat m ↔ n ≤ m := Int.ofNat_le
  have lt (n m : Nat) : Int.ofNat n < Int.ofNat m ↔ n < m := Int.ofNat_lt
  simp only [fle_D,fsplit_D,high,same,magNat]
  cases sb : b.msb <;> simp only [Bool.false_eq_true,if_false,if_true,
    show (0#1 == 0#1) = true from rfl,show (1#1 == 0#1) = false from rfl,
    show (1#1 == 1#1) = true from rfl,Bool.false_and,Bool.true_and,
    midEq,Sail.BitVec.toNatInt,mid,low]
  all_goals split <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq,GE.ge,GT.gt,le,lt] <;> omega

theorem fleDifferent (a b : Word) (diff : a.msb ≠ b.msb) :
    (fle_D a b true).1 = (a.msb || (((magnitude a).toNat == 0) && ((magnitude b).toNat == 0))) := by
  simp only [fle_D,fsplit_D,high,sailNeg,sailPos]
  cases sa : a.msb <;> cases sb : b.msb <;> simp [sa,sb] at diff ⊢

private theorem opposite (a b : Word) (x y za zb ab ba : Bool) (diff : x ≠ y) :
    (if (x && za && (!y && zb)) then a
      else if (y && zb && (!x && za)) then b
      else if x || (za && zb) then a else b) =
    (if (if x != y then x else if x then ba else ab) then a else b) := by
  cases x <;> cases y <;> cases za <;> cases zb <;> first | contradiction | rfl

theorem numericMin (a b : Word) (ha : nan a = false) (hb : nan b = false) :
    Binary64.minValue a b = minimum .riscv64 a b := by
  simp only [Binary64.minValue,minimum,sailNan,ha,hb,Bool.false_and,Bool.or_self,
    Bool.false_eq_true,if_false,sailNeg,sailPos,less]
  by_cases same : a.msb = b.msb
  · simp only [fleSame a b same, same]
    have eq : (magnitude a).toNat = (magnitude b).toNat → a = b := by
      rw [magNat,magNat]
      intro he
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.msb_eq_decide,BitVec.msb_eq_decide] at same
      have := Bool.eq_iff_iff.mp same
      simp only [decide_eq_true_eq] at this
      omega
    cases b.msb <;> simp only [bne_self_eq_false,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,Bool.false_and,Bool.and_false,decide_eq_true_eq,BitVec.lt_def] <;>
      split <;> split <;> first | rfl | exact eq (by omega) | exact (eq (by omega)).symm
  · simp only [fleDifferent a b same]
    exact opposite a b a.msb b.msb ((magnitude a).toNat == 0) ((magnitude b).toNat == 0)
      (decide (magnitude a < magnitude b)) (decide (magnitude b < magnitude a)) same

theorem selfEq (x : Word) : Binary64.eqValue x x = !nan x := by
  simp [Binary64.eqValue,nanEq]

theorem guardedMin (a b : Word) :
    (if Binary64.eqValue a a && Binary64.eqValue b b then Binary64.minValue a b
     else 0x7ff8000000000000#64) = minimum .riscv64 a b := by
  rw [selfEq,selfEq]
  cases ha : nan a <;> cases hb : nan b
  · exact numericMin _ _ ha hb
  all_goals simp only [minimum,ha,hb,Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
    Bool.true_or,Bool.false_or,Bool.false_eq_true,if_false,if_true] <;> rfl

end Libp2p.PeerScore.RISCV64
