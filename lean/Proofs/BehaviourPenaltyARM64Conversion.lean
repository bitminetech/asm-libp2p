import Proofs.BehaviourPenaltyRounding
import Proofs.DecayARM64Rounding

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem roundAtCount (n : Nat) :
    Libp2p.Decay.round n ((n.log2 : Int) - 52) = countSignificand n := by
  by_cases fits : n.log2 ≤ 52
  · have small : (n.log2 : Int) - 52 ≤ 0 := by omega
    simp only [Libp2p.Decay.round, if_pos small, countSignificand, if_pos fits]
    have shift : (-((n.log2 : Int) - 52)).toNat = 52 - n.log2 := by omega
    rw [shift]
  · have large : ¬ (n.log2 : Int) - 52 ≤ 0 := by omega
    simp only [Libp2p.Decay.round, if_neg large, countSignificand, if_neg fits]
    have shift : ((n.log2 : Int) - 52).toNat = n.log2 - 52 := by omega
    rw [shift, nearest]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have same : (2^(n.log2 - 52) = 2 * (n % 2^(n.log2 - 52))) ↔
        (2 * (n % 2^(n.log2 - 52)) = 2^(n.log2 - 52)) := eq_comm
    simp only [same]

private theorem countRoundProduct (count : Word) :
    (Libp2p.Decay.roundProduct false count.toNat 0).1 = (roundedCount count).1 := by
  by_cases zero : count.toNat = 0
  · have countZero : count = 0#64 := BitVec.eq_of_toNat_eq zero
    subst count
    decide +kernel
  have bound := countPrecision zero
  have bits : count.toNat.log2 < 64 := (Nat.log2_lt zero).2 count.isLt
  rw [countValue zero]
  unfold Libp2p.Decay.roundProduct
  rw [if_neg zero]
  have q : max (-1074) (0 + Int.ofNat count.toNat.log2 - 52) = (count.toNat.log2 : Int) - 52 := by
    rw [Int.zero_add]
    apply Int.max_eq_right
    change -1074 ≤ (count.toNat.log2 : Int) - 52
    omega
  dsimp only
  rw [q, Int.sub_zero, roundAtCount]
  generalize h : countSignificand count.toNat = pair at bound ⊢
  obtain ⟨sig, inexact⟩ := pair
  obtain ⟨low, high⟩ := bound
  dsimp only
  dsimp only at low high
  have normal : ¬((count.toNat.log2 : Int) - 52 = -1074 ∧ sig < 2 ^ 52) := by omega
  rw [if_neg normal]
  have carry : (2 ^ 53 ≤ sig) ↔ sig = 2 ^ 53 := by omega
  simp only [carry]
  have noOverflow :
      ¬ (count.toNat.log2 : Int) - 52 + (if sig = 2 ^ 53 then 1076 else 1075) ≥ 2047 := by
    split <;> omega
  rw [if_neg noOverflow]
  have exp :
      ((count.toNat.log2 : Int) - 52 + (if sig = 2 ^ 53 then 1076 else 1075)).toNat =
        1022 + count.toNat.log2 + (if sig = 2 ^ 53 then 2 else 1) := by split <;> omega
  rw [exp]
  rfl

theorem ucvtf_value (count : Word) :
    (fixedToFp fpFormat64 true .RNE 0 count).1 = (roundedCount count).1 := by
  by_cases zero : count = 0#64
  · subst count
    decide +kernel
  have fromDyadic := Libp2p.Decay.ARM64.roundDyadic_value count.toNat false 0
  have lift : (fixedToFp fpFormat64 true .RNE 0 count).1 =
      BitVec.ofNat 64 (roundDyadic fpFormat64 .RNE false count.toNat 0 false).1 := by
    simp only [fixedToFp, beq_iff_eq, zero, if_false, if_true, Bool.not_true, Bool.false_and, Bool.false_eq_true]
    rfl
  exact lift.trans (fromDyadic.trans (countRoundProduct count))

private theorem dyadicCountFlags (n : Nat) (nonzero : n ≠ 0) (bound : n < 2^64) :
    (roundDyadic fpFormat64 .RNE false n 0 false).2 =
      (if (countSignificand n).2 then fpsrIXC else 0#32) := by
  let power : Int := (n.log2 : Int) - 52
  have bits : n.log2 < 64 := (Nat.log2_lt nonzero).2 bound
  have powerEq : 0 + Int.ofNat (n.log2 + 1) - Int.ofNat 53 = power := by
    change 0 + ((n.log2 + 1 : Nat) : Int) - ((53 : Nat) : Int) = _
    dsimp only [power]
    omega
  have positive : ¬ power < -1074 := by dsimp [power]; omega
  have rounded := Libp2p.Decay.ARM64.roundedAt n nonzero (0 - power) false
  have quantized : Libp2p.Decay.round n (-(0 - power)) = countSignificand n := by
    simpa [Int.zero_sub, Int.neg_neg, power] using roundAtCount n
  rw [quantized] at rounded
  change (let (whole, guard, sticky) :=
    if 0 - power ≥ 0 then (n <<< (0 - power).toNat, false, false)
    else rshiftWithRoundSticky (n.log2 + 2) n (-(0 - power)).toNat false
    (if fpRoundIncrement false .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole,
      guard || sticky)) = _ at rounded
  unfold roundDyadic
  simp only [Bool.not_false, Bool.and_true, beq_iff_eq, nonzero, if_false]
  change (let expNorm := 0 + Int.ofNat (n.log2 + 1) - Int.ofNat 53
    let q := if (decide (expNorm < -1074)) = true then -1074 else expNorm
    let triple :=
      if 0 - q ≥ 0 then (n <<< (0 - q).toNat, false, false)
      else rshiftWithRoundSticky (n.log2 + 2) n (-(0 - q)).toNat false
    let inexact := triple.2.1 || triple.2.2
    let rounded := if fpRoundIncrement false .RNE ((triple.1 &&& 1) != 0) triple.2.1 triple.2.2
      then triple.1 + 1 else triple.1
    let packed := if rounded ≥ 2^53 then (rounded >>> 1, q + 1) else (rounded, q)
    if packed.2 > 971 then (fpFormat64.packInf false, fpsrOFC ||| fpsrIXC)
    else
      let flag := (if decide (expNorm < -1074) && inexact then fpsrUFC else 0#32) |||
        (if inexact then fpsrIXC else 0#32)
      if packed.1 < 2^52 then (fpFormat64.packNat false 0 packed.1, flag)
      else (fpFormat64.packNat false (packed.2 - (-1074) + 1).toNat (packed.1 - 2^52), flag)).2 = _
  dsimp only
  rw [powerEq]
  simp only [decide_eq_false positive, Bool.false_eq_true, if_false]
  generalize h : (if 0 - power ≥ 0 then (n <<< (0 - power).toNat, false, false)
    else rshiftWithRoundSticky (n.log2 + 2) n (-(0 - power)).toNat false) = triple at rounded ⊢
  obtain ⟨whole, guard, sticky⟩ := triple
  dsimp only at rounded ⊢
  have exactFlag := congrArg Prod.snd rounded
  dsimp only at exactFlag
  rw [exactFlag]
  simp only [decide_eq_false positive, Bool.false_and, Bool.false_eq_true, if_false, BitVec.zero_or]
  have noOverBase : ¬ power > 971 := by dsimp [power]; omega
  have noOverCarry : ¬ power + 1 > 971 := by dsimp [power]; omega
  generalize (if fpRoundIncrement false .RNE ((whole &&& 1) != 0) guard sticky
      then whole + 1 else whole) = roundedValue
  by_cases carry : roundedValue ≥ 2^53
  · simp only [if_pos carry, if_neg noOverCarry]
    split <;> rfl
  · simp only [if_neg carry, if_neg noOverBase]
    split <;> rfl

theorem ucvtf_flags (count : Word) :
    (fixedToFp fpFormat64 true .RNE 0 count).2 =
      (if (roundedCount count).2.inexact then fpsrIXC else 0#32) := by
  by_cases zero : count = 0#64
  · subst count
    decide +kernel
  have nonzero : count.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  have lhs : (fixedToFp fpFormat64 true .RNE 0 count).2 =
      (roundDyadic fpFormat64 .RNE false count.toNat 0 false).2 := by
    simp only [fixedToFp, beq_iff_eq, zero, if_false, if_true, Bool.not_true,
      Bool.false_and, Bool.false_eq_true]
    rfl
  rw [lhs, dyadicCountFlags _ nonzero count.isLt, countValue nonzero]

end Libp2p.BehaviourPenalty.ARM64
