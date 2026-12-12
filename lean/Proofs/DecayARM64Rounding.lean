import Proofs.DecayRounding
import Arm64.Trusted.ISA.Float

namespace Libp2p.Decay.ARM64

open Arm64

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- The pinned ARM64 model computes the same nearest-even quotient at its
    chosen quantum. Its large-shift saturation keeps the inexact bit. -/
theorem roundedAt (coefficient : Nat) (nonzero : coefficient ≠ 0)
    (shift : Int) (negative : Bool) :
    let (whole, guard, sticky) :=
      if shift ≥ 0 then (coefficient <<< shift.toNat, false, false)
      else rshiftWithRoundSticky (coefficient.log2 + 2) coefficient (-shift).toNat false
    (if fpRoundIncrement negative .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole,
      guard || sticky) = round coefficient (-shift) := by
  dsimp only
  by_cases left : 0 ≤ shift
  · have neg : -shift ≤ 0 := by omega
    simp [left, round, neg, fpRoundIncrement, Nat.shiftLeft_eq]
  · have right : 0 < -shift := by omega
    let n := (-shift).toNat
    have natEq : (n : Int) = -shift := Int.toNat_of_nonneg (by omega)
    have npos : 0 < n := by omega
    have viaBits := round_guard_sticky coefficient n npos
    change round coefficient (n : Int) = _ at viaBits
    rw [natEq] at viaBits
    rw [if_neg left, viaBits]
    change (let (whole, guard, sticky) :=
      rshiftWithRoundSticky (coefficient.log2 + 2) coefficient n false
      (if fpRoundIncrement negative .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole,
        guard || sticky)) = _
    unfold rshiftWithRoundSticky
    by_cases large : n > coefficient.log2 + 2
    · rw [if_pos large]
      have wholeZero : coefficient >>> n = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt ((Nat.log2_lt nonzero).mp (by omega))
      have guardZero : coefficient >>> (n - 1) = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt ((Nat.log2_lt nonzero).mp (by omega))
      have stickyFull : coefficient &&& ((1 <<< (n - 1)) - 1) = coefficient := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_eq_of_lt ((Nat.log2_lt nonzero).mp (by omega))
      simp [wholeZero, guardZero, stickyFull, fpRoundIncrement]
    · rw [if_neg large]
      simp only [Bool.or_false, fpRoundIncrement]
      split <;> simp_all

theorem pack_eq (negative : Bool) (exponent fraction : Nat)
    (expBound : exponent < 2048) (fracBound : fraction < 2^52) :
    BitVec.ofNat 64 (fpFormat64.packNat negative exponent fraction) =
      encode negative exponent fraction := by
  unfold FpFormat.packNat encode
  change BitVec.ofNat 64
      ((if negative then 2^63 else 0) ||| ((exponent % 2048) <<< 52) ||| (fraction % 2^52)) = _
  rw [Nat.mod_eq_of_lt expBound, Nat.mod_eq_of_lt fracBound]
  have high : exponent <<< 52 < 2^63 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_lt_mul_of_pos_right expBound (by decide)
  have signOr : ((if negative then 2^63 else 0) ||| (exponent <<< 52)) =
      (if negative then 2^63 else 0) + (exponent <<< 52) := by
    cases negative
    · simp
    · exact (Nat.two_pow_add_eq_or_of_lt high 1).symm
  rw [signOr, Nat.shiftLeft_eq]
  have signMultiple (b : Bool) : (if b then 2^63 else 0) = (if b then 2048 else 0) * 2^52 := by
    cases b <;> decide
  rw [signMultiple, ← Nat.add_mul]
  rw [Nat.mul_comm _ (2^52), ← Nat.two_pow_add_eq_or_of_lt fracBound]

theorem roundedUpper (coefficient : Nat) (nonzero : coefficient ≠ 0) (power : Int) :
    let quantum := max (-1074) (power + (coefficient.log2 : Int) - 52)
    (round coefficient (quantum - power)).1 ≤ 2^53 := by
  dsimp only
  let quantum := max (-1074) (power + (coefficient.log2 : Int) - 52)
  change (round coefficient (quantum - power)).1 ≤ _
  have quantumBound : power + (coefficient.log2 : Int) - 52 ≤ quantum := Int.le_max_right _ _
  have coefficientBound : coefficient < 2^(coefficient.log2 + 1) :=
    (Nat.log2_lt nonzero).mp (by omega)
  by_cases fraction : quantum - power ≤ 0
  · rw [round, if_pos fraction]
    change coefficient * 2 ^ (-(quantum - power)).toNat ≤ 2^53
    have expBound : coefficient.log2 + 1 + (-(quantum - power)).toNat ≤ 53 := by omega
    have bound := Nat.mul_lt_mul_of_pos_right coefficientBound (Nat.two_pow_pos (-(quantum-power)).toNat)
    rw [← Nat.pow_add] at bound
    exact Nat.le_trans (Nat.le_of_lt bound)
      (Nat.pow_le_pow_right (by decide) expBound)
  · rw [round, if_neg fraction]
    let n := (quantum - power).toNat
    let q := coefficient / 2 ^ n
    have expBound : coefficient.log2 + 1 ≤ 53 + n := by
      dsimp only [n]
      omega
    have quotientBound : q < 2^53 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).mpr
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le coefficientBound (Nat.pow_le_pow_right (by decide) expBound)
    change q + (if _ then 1 else 0) ≤ 2^53
    split <;> omega

theorem roundedLower (coefficient : Nat) (nonzero : coefficient ≠ 0) (power quantum : Int)
    (normal : quantum = power + (coefficient.log2 : Int) - 52) :
    2^52 ≤ (round coefficient (quantum - power)).1 := by
  have coefficientBound : 2^coefficient.log2 ≤ coefficient := (Nat.le_log2 nonzero).mp (Nat.le_refl _)
  by_cases fraction : quantum - power ≤ 0
  · rw [round, if_pos fraction]
    have expBound : coefficient.log2 + (-(quantum - power)).toNat = 52 := by omega
    have bound := Nat.mul_le_mul_right (2 ^ (-(quantum-power)).toNat) coefficientBound
    rwa [← Nat.pow_add, expBound] at bound
  · rw [round, if_neg fraction]
    let n := (quantum - power).toNat
    have expBound : 52 + n = coefficient.log2 := by dsimp only [n]; omega
    have quotientBound : 2^52 ≤ coefficient / 2 ^ n := by
      apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos n)).mpr
      rwa [← Nat.pow_add, expBound]
    exact Nat.le_trans quotientBound (Nat.le_add_right _ _)

private theorem roundProduct_nonzero (negative : Bool) (coefficient : Nat) (power : Int)
    (nonzero : coefficient ≠ 0) :
    let q := max (-1074) (power + Int.ofNat coefficient.log2 - 52)
    let sig := (round coefficient (q - power)).1
    (roundProduct negative coefficient power).1 =
      if q = -1074 ∧ sig < 2^52 then encode negative 0 sig
      else let carry := 2^53 ≤ sig
           let exponent := q + if carry then 1076 else 1075
           if exponent ≥ 2047 then encode negative 2047 0
           else encode negative exponent.toNat ((if carry then sig / 2 else sig) - 2^52) := by
  unfold roundProduct
  rw [if_neg nonzero]
  dsimp only
  let q := max (-1074) (power + Int.ofNat coefficient.log2 - 52)
  let sig := (round coefficient (q - power)).1
  by_cases subnormal : q = -1074 ∧ sig < 2^52
  · rw [if_pos subnormal, if_pos subnormal]
  · rw [if_neg subnormal, if_neg subnormal]
    by_cases over : q + (if 2^53 ≤ sig then 1076 else 1075) ≥ 2047
    · rw [if_pos over, if_pos over]
    · rw [if_neg over, if_neg over]

/-- ARM64 and RV64D differ in the tininess rule for the status flag, but both
    architectural profiles round the stored binary64 word the same way. -/
theorem roundDyadic_value (coefficient : Nat) (negative : Bool) (power : Int) :
    BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE negative coefficient power false).1 =
      (roundProduct negative coefficient power).1 := by
  by_cases zero : coefficient = 0
  · subst coefficient
    simpa [roundDyadic, roundProduct, FpFormat.packZero] using pack_eq negative 0 0 (by decide) (by decide)
  let top := power + Int.ofNat coefficient.log2 - 52
  let quantum := max (-1074) top
  let sig := (round coefficient (quantum - power)).1
  have upper : sig ≤ 2^53 := roundedUpper coefficient zero power
  have qLower : -1074 ≤ quantum := Int.le_max_left _ _
  have sigLower (larger : quantum ≠ -1074) : 2^52 ≤ sig := by
    apply roundedLower _ zero
    change max (-1074) top = top
    apply Int.max_eq_right
    by_cases ordered : -1074 ≤ top
    · exact ordered
    · have same : quantum = -1074 := Int.max_eq_left (by omega)
      exact (larger same).elim
  have norm : power + (Int.ofNat (coefficient.log2 + 1)) - Int.ofNat 53 = top := by
    change power + ((coefficient.log2 + 1 : Nat) : Int) - 53 = power + (coefficient.log2 : Int) - 52
    omega
  have quantumEq : (if top < -1074 then -1074 else top) = quantum := by
    unfold quantum
    split
    · exact (Int.max_eq_left (by omega)).symm
    · exact (Int.max_eq_right (by omega)).symm
  have roundSign : -(power - quantum) = quantum - power := by omega
  have roundedEq : (round coefficient (-(power - quantum))).1 = sig :=
    congrArg (fun k => (round coefficient k).1) roundSign
  have rounded := (congrArg Prod.fst (roundedAt coefficient zero (power - quantum) negative)).trans roundedEq
  rw [roundProduct_nonzero _ _ _ zero]
  unfold roundDyadic
  simp only [Bool.not_false, Bool.and_true, beq_iff_eq, zero, if_false, decide_eq_true_eq]

  change BitVec.ofNat 64
    (let expNorm := power + Int.ofNat (coefficient.log2+1) - Int.ofNat 53
     let q := if expNorm < -1074 then -1074 else expNorm
     let (whole, guard, sticky) :=
       if power - q ≥ 0 then (coefficient <<< (power - q).toNat, false, false)
       else rshiftWithRoundSticky (coefficient.log2 + 1 + 1) coefficient (-(power - q)).toNat false
     let rounded := if fpRoundIncrement negative .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole
     let (final, outPower) := if rounded ≥ 2^53 then (rounded >>> 1, q + 1) else (rounded, q)
     let inexact := guard || sticky
     let flags := (if decide (expNorm < -1074) && inexact then fpsrUFC else 0#32) |||
       (if inexact then fpsrIXC else 0#32)
     (if outPower > 971 then (fpFormat64.packInf negative, fpsrOFC ||| fpsrIXC)
      else if final < 2^52 then (fpFormat64.packNat negative 0 final, flags)
      else (fpFormat64.packNat negative (outPower - (-1074) + 1).toNat (final - 2^52), flags)).1)
      = _
  rw [norm]
  dsimp only
  rw [quantumEq]
  -- Match the model's guard/sticky calculation with its equivalent quotient.
  have armRounded :
      (let (whole, guard, sticky) :=
        if power - quantum ≥ 0 then (coefficient <<< (power - quantum).toNat, false, false)
        else rshiftWithRoundSticky (coefficient.log2 + 1 + 1) coefficient (-(power - quantum)).toNat false
       if fpRoundIncrement negative .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole) = sig := rounded
  generalize saved : (if power - quantum ≥ 0 then
      (coefficient <<< (power - quantum).toNat, false, false)
      else rshiftWithRoundSticky (coefficient.log2 + 1 + 1) coefficient (-(power - quantum)).toNat false) = parts at *
  obtain ⟨whole, guard, sticky⟩ := parts
  dsimp only at armRounded ⊢
  rw [armRounded]
  let flags := (if decide (top < -1074) && (guard || sticky) then fpsrUFC else 0#32) |||
    (if guard || sticky then fpsrIXC else 0#32)
  change (BitVec.ofNat 64
    (let (final, finalPower) := if sig ≥ 2^53 then (sig >>> 1, quantum + 1) else (sig, quantum)
     (if finalPower > 971 then (fpFormat64.packInf negative, fpsrOFC ||| fpsrIXC)
      else if final < 2^52 then (fpFormat64.packNat negative 0 final, flags)
      else (fpFormat64.packNat negative (finalPower - (-1074) + 1).toNat (final - 2^52), flags)).1)) =
    (if quantum = -1074 ∧ sig < 2^52 then encode negative 0 sig
     else let carry := 2^53 ≤ sig
          let exponent := quantum + if carry then 1076 else 1075
          if exponent ≥ 2047 then encode negative 2047 0
          else encode negative exponent.toNat ((if carry then sig / 2 else sig) - 2^52))

  by_cases carry : 2^53 ≤ sig
  · have val : sig = 2^53 := by omega
    have full : ¬ (quantum = -1074 ∧ sig < 2^52) := by omega
    simp only [if_pos carry, if_neg full]
    have half : sig >>> 1 = 2^52 := by rw [val] <;> decide
    have half' : sig / 2 = 2^52 := by rw [val] <;> decide
    rw [half, half']
    simp only [Nat.lt_irrefl, if_false, Nat.sub_self]
    have same : quantum + 1 - (-1074) + 1 = quantum + 1076 := by omega
    rw [same]
    by_cases over : quantum + 1076 ≥ 2047
    · have e : quantum + 1 > 971 := by omega
      rw [if_pos e, if_pos over]
      exact pack_eq negative 2047 0 (by decide) (by decide)
    · have e : ¬ quantum + 1 > 971 := by omega
      rw [if_neg e, if_neg over]
      exact pack_eq negative _ 0 (by omega) (by decide)
  · simp only [if_neg carry]
    by_cases small : sig < 2^52
    · have q : quantum = -1074 := Classical.byContradiction (fun hn => Nat.not_lt_of_ge (sigLower hn) small)
      have noOver : ¬ quantum > 971 := by omega
      rw [if_neg noOver, if_pos small, if_pos (And.intro q small)]
      exact pack_eq negative 0 sig (by decide) small
    · have full : ¬ (quantum = -1074 ∧ sig < 2^52) := fun h => small h.2
      rw [if_neg full]
      by_cases over : quantum + 1075 ≥ 2047
      · have e : quantum > 971 := by omega
        rw [if_pos e, if_pos over]
        exact pack_eq negative 2047 0 (by decide) (by decide)
      · have e : ¬ quantum > 971 := by omega
        have same : quantum - (-1074) + 1 = quantum + 1075 := by omega
        rw [if_neg e, if_neg over, if_neg small, same]
        exact pack_eq negative _ _ (by omega) (by omega)

end Libp2p.Decay.ARM64
