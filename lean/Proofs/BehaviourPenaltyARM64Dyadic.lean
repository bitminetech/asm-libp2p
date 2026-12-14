import Proofs.BehaviourPenaltyUnits
import Proofs.DecayARM64Rounding

namespace Libp2p.BehaviourPenalty.ARM64

open Arm64

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem flag_projection (sign : Bool) (m : Nat) (power : Int) (nz : m ≠ 0) :
    let top := power + Int.ofNat m.log2 - 52
    let q := max (-1074) top
    let (rounded, inexact) := Libp2p.Decay.round m (q - power)
    (roundDyadic fpFormat64 .RNE sign m power false).2 =
      if q + (if rounded ≥ 2^53 then 1 else 0) > 971 then fpsrOFC ||| fpsrIXC
      else (if decide (top < -1074) && inexact then fpsrUFC else 0#32) |||
        (if inexact then fpsrIXC else 0#32) := by
  let top := power + Int.ofNat m.log2 - 52
  let q := max (-1074) top
  let rounded := Libp2p.Decay.round m (q - power)
  have norm : power + Int.ofNat (m.log2 + 1) - Int.ofNat 53 = top := by
    change power + ((m.log2 + 1 : Nat) : Int) - 53 = power + (m.log2 : Int) - 52
    omega
  have select : (if top < -1074 then -1074 else top) = q := by
    unfold q
    split
    · exact (Int.max_eq_left (by omega)).symm
    · exact (Int.max_eq_right (by omega)).symm
  let parts := if power - q ≥ 0 then (m <<< (power - q).toNat, false, false)
    else rshiftWithRoundSticky (m.log2 + 1 + 1) m (-(power - q)).toNat false
  have matchParts :
      (let (whole, guard, sticky) := parts
       (if fpRoundIncrement sign .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole,
        guard || sticky)) = rounded := by
    have exactParts := Libp2p.Decay.ARM64.roundedAt m nz (power - q) sign
    have shift : -(power - q) = q - power := by omega
    exact exactParts.trans (congrArg (Libp2p.Decay.round m) shift)
  unfold roundDyadic
  simp only [Bool.not_false, Bool.and_true, beq_iff_eq, nz, if_false, decide_eq_true_eq]
  change
    (let expNorm := power + Int.ofNat (m.log2+1) - Int.ofNat 53
     let outQuantum := if expNorm < -1074 then -1074 else expNorm
     let (whole, guard, sticky) :=
       if power - outQuantum ≥ 0 then (m <<< (power - outQuantum).toNat, false, false)
       else rshiftWithRoundSticky (m.log2 + 1 + 1) m (-(power - outQuantum)).toNat false
     let r := if fpRoundIncrement sign .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole
     let (final, outPower) := if r ≥ 2^53 then (r >>> 1, outQuantum + 1) else (r, outQuantum)
     let flags := (if decide (expNorm < -1074) && (guard || sticky) then fpsrUFC else 0#32) |||
       (if guard || sticky then fpsrIXC else 0#32)
     (if outPower > 971 then (fpFormat64.packInf sign, fpsrOFC ||| fpsrIXC)
      else if final < 2^52 then (fpFormat64.packNat sign 0 final, flags)
      else (fpFormat64.packNat sign (outPower - (-1074) + 1).toNat (final - 2^52), flags)).2)
       = _
  simp only [norm, select]
  generalize saved : parts = compute at matchParts
  have partsEq : (if power - q ≥ 0 then (m <<< (power - q).toNat, false, false)
       else rshiftWithRoundSticky (m.log2 + 1 + 1) m (-(power - q)).toNat false) = compute := saved
  rw [partsEq]
  obtain ⟨whole, guard, sticky⟩ := compute
  dsimp only at matchParts ⊢
  have roundedEq := congrArg Prod.fst matchParts
  have inexactEq := congrArg Prod.snd matchParts
  change (if fpRoundIncrement sign .RNE ((whole &&& 1) != 0) guard sticky then whole + 1 else whole) =
    rounded.1 at roundedEq
  change (guard || sticky) = rounded.2 at inexactEq
  rw [roundedEq, inexactEq]
  change _ = (if q + (if rounded.1 ≥ 2^53 then 1 else 0) > 971 then fpsrOFC ||| fpsrIXC
    else (if decide (top < -1074) && rounded.2 then fpsrUFC else 0#32) |||
      (if rounded.2 then fpsrIXC else 0#32))
  generalize out : rounded = result
  obtain ⟨r, ix⟩ := result
  dsimp only
  have secondIf {p : Prop} [Decidable p] (a b : Nat × BitVec 32) :
      (if p then a else b).2 = (if p then a.2 else b.2) := by
    by_cases h : p <;> simp [h]
  by_cases carry : 2^53 ≤ r
  · simp only [if_pos carry, secondIf, ite_self]
  · simp only [if_neg carry, Int.add_zero, secondIf, ite_self]


def roundFlags (flags : Exceptions) : BitVec 32 :=
  (if flags.overflow then fpsrOFC else 0#32) |||
  (if flags.inexact then fpsrIXC else 0#32)

private theorem falseTiny (m p : Nat)
    (tiny : ((p : Int) - 1074) + Int.ofNat m.log2 - 52 < -1074) :
    (Libp2p.Decay.round m (max (-1074) (((p : Int) - 1074) + Int.ofNat m.log2 - 52) -
      ((p : Int) - 1074))).2 = false := by
  rw [Int.max_eq_left (Int.le_of_lt tiny)]
  have dist : (-1074 : Int) - ((p : Int) - 1074) ≤ 0 := by omega
  simp [Libp2p.Decay.round, dist]

theorem roundDyadic_exactUnits (negative : Bool) (m scale : Nat) :
    let actual := roundDyadic fpFormat64 .RNE negative m ((scale : Int) - 1074) false
    let result := roundUnits negative (m * 2^scale)
    BitVec.ofNat 64 actual.1 = result.1 ∧ actual.2 = roundFlags result.2 := by
  let power := (scale : Int) - 1074
  let expected := roundUnits negative (m*2^scale)
  have bridge := dyadicUnitsRound negative m scale
  refine ⟨(Libp2p.Decay.ARM64.roundDyadic_value m negative power).trans bridge.1, ?_⟩
  by_cases zero : m = 0
  · subst m
    simp [roundDyadic, roundFlags, roundUnits]
  rw [flag_projection _ _ _ zero]
  obtain ⟨_, overflow, inexact, _⟩ := bridge
  change (Libp2p.Decay.roundProduct negative m power).2.overflow = expected.2.overflow at overflow
  change (Libp2p.Decay.roundProduct negative m power).2.inexact = expected.2.inexact at inexact
  rw [roundFlags, ← overflow, ← inexact]
  let top := power + Int.ofNat m.log2 - 52
  let q := max (-1074) top
  let rr := Libp2p.Decay.round m (q-power)
  have noUnder : (decide (top < -1074) && rr.2) = false := by
    by_cases tiny : top < -1074
    · have exactRound : rr.2 = false := falseTiny m scale tiny
      simp [exactRound]
    · simp [tiny]
  dsimp only
  change (if q + (if rr.1 ≥ 2^53 then 1 else 0) > 971 then fpsrOFC ||| fpsrIXC
    else (if decide (top < -1074) && rr.2 then fpsrUFC else 0#32) |||
      (if rr.2 then fpsrIXC else 0#32)) = _
  simp only [noUnder, Bool.false_eq_true, if_false, BitVec.zero_or]
  have describe : (Libp2p.Decay.roundProduct negative m power).2 =
      if q = -1074 ∧ rr.1 < 2^52 then {underflow := rr.2, inexact := rr.2}
      else if q + (if 2^53 ≤ rr.1 then 1076 else 1075) ≥ 2047 then
        {overflow := true, inexact := true}
      else {underflow := rr.2 && decide (power + Int.ofNat m.log2 = -1023 ∧
        (Libp2p.Decay.round m (power + Int.ofNat m.log2 - 52 - power)).1 < 2^53), inexact := rr.2} := by
    unfold Libp2p.Decay.roundProduct
    rw [if_neg zero]
    dsimp only
    by_cases sub : q = -1074 ∧ rr.1 < 2^52
    · rw [if_pos sub, if_pos sub]
    · rw [if_neg sub, if_neg sub]
      by_cases over : q + (if 2^53 ≤ rr.1 then 1076 else 1075) ≥ 2047
      · rw [if_pos over, if_pos over]
      · rw [if_neg over, if_neg over]
  rw [describe]
  by_cases sub : q = -1074 ∧ rr.1 < 2^52
  · have qEq : q = -1074 := sub.1
    have small : ¬ 2^53 ≤ rr.1 := by omega
    have noOver : ¬ q + (if rr.1 ≥ 2^53 then 1 else 0) > 971 := by
      simp [small, qEq]
    simp only [if_pos sub, if_neg noOver, Bool.false_eq_true, if_false, BitVec.zero_or]
  · rw [if_neg sub]
    have same : (q + (if rr.1 ≥ 2^53 then 1 else 0) > 971) ↔
        (q + (if 2^53 ≤ rr.1 then 1076 else 1075) ≥ 2047) := by
      by_cases carry : 2^53 ≤ rr.1 <;> simp [carry] <;> omega
    simp only [same]
    by_cases over : q + (if 2^53 ≤ rr.1 then 1076 else 1075) ≥ 2047
    · simp only [if_pos over, if_true]
    · simp only [if_neg over, Bool.false_eq_true, if_false, BitVec.zero_or]

end Libp2p.BehaviourPenalty.ARM64
