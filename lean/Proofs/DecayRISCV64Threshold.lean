import Proofs.DecayRISCV64Numerics
import Proofs.DecayRISCV64Scalar
import Init.Data.BitVec.Bitblast

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev reg (n : BitVec 5) : regidx := .Regidx n

theorem magnitude_components (word : Word) :
    magnitude word = fraction word + 2^52 * exponent word := by
  unfold magnitude fraction exponent
  rw [show 2^63 = 2^52 * 2048 by decide +kernel, Nat.mod_mul]

theorem nan_magnitude (word : Word) :
    isNaN word = decide (0x7ff0000000000000 < magnitude word) := by
  have mag := magnitude_components word
  have expBound : exponent word < 2048 := Nat.mod_lt _ (by decide)
  have fracBound : fraction word < 2^52 := Nat.mod_lt _ (by decide)
  unfold isNaN
  by_cases exp : exponent word = 2047
  · by_cases frac : fraction word = 0
    · have below : ¬ 0x7ff0000000000000 < magnitude word := by omega
      simp [exp, frac, below]
    · have above : 0x7ff0000000000000 < magnitude word := by omega
      simp [exp, frac, above]
  · have below : ¬ 0x7ff0000000000000 < magnitude word := by omega
    have falseExp : (exponent word == 2047) = false := beq_eq_false_iff_ne.mpr exp
    simp [falseExp, below]

theorem sign_value (word : Word) : sign word = decide (word.toInt < 0) := by
  unfold sign
  change word.getLsbD (64 - 1) = _
  rw [← BitVec.msb_eq_getLsbD_last]
  exact BitVec.msb_eq_toInt

def raisedFlags (flags : Flags) : BitVec 5 :=
  (if flags.invalid then 16 else 0) ||| (if flags.overflow then 4 else 0) |||
    (if flags.underflow then 2 else 0) ||| (if flags.inexact then 1 else 0)

def cutoff (product threshold : Word) (flags : BitVec 5) : Word × BitVec 5 :=
  let productMagnitude := (product <<< (1 : Nat)) >>> (1 : Nat)
  let thresholdMagnitude := (threshold <<< (1 : Nat)) >>> (1 : Nat)
  if decide (0x7ff0000000000000 < productMagnitude.toNat) ||
      decide (0x7ff0000000000000 < thresholdMagnitude.toNat) then
    (product, flags ||| 16)
  else if decide (threshold.toInt < 0) then (product, flags)
  else if thresholdMagnitude.toNat ≤ productMagnitude.toNat then (product, flags)
  else (0, flags)

private theorem raise_invalid (flags : Flags) :
    raisedFlags { flags with invalid := true } = raisedFlags flags ||| 16 := by
  cases flags with
  | mk invalid overflow underflow inexact =>
    cases invalid <;> cases overflow <;> cases underflow <;> cases inexact <;> rfl

private theorem cutoff_magnitude (product threshold : Word) (flags : BitVec 5) :
    cutoff product threshold flags =
      if decide (0x7ff0000000000000 < magnitude product) ||
          decide (0x7ff0000000000000 < magnitude threshold) then (product, flags ||| 16)
      else if decide (threshold.toInt < 0) then (product, flags)
      else if magnitude threshold ≤ magnitude product then (product, flags)
      else (0, flags) := by
  simp only [cutoff, magnitude_field]

theorem cutoff_exact (product threshold : Word) (flags : Flags) :
    cutoff product threshold (raisedFlags flags) =
      (update product threshold,
        raisedFlags { flags with invalid := flags.invalid || isNaN product || isNaN threshold }) := by
  rw [cutoff]
  simp only [magnitude_field]
  simp only [← nan_magnitude, ← sign_value]
  cases hp : isNaN product <;> cases ht : isNaN threshold <;>
    cases hn : sign threshold <;> by_cases less : magnitude product < magnitude threshold <;>
    simp [hp, ht, hn, less, raise_invalid, update, below, Nat.not_le.mpr, Nat.le_of_not_lt]

set_option maxRecDepth 4096

@[local simp] private theorem site_504 :
    (sites.find? fun site => site.offset == 504) = some sites11[1] := rfl

@[local simp] private theorem site_508 :
    (sites.find? fun site => site.offset == 508) = some sites11[2] := rfl

@[local simp] private theorem site_512 :
    (sites.find? fun site => site.offset == 512) = some sites11[3] := rfl

@[local simp] private theorem site_516 :
    (sites.find? fun site => site.offset == 516) = some sites11[4] := rfl

@[local simp] private theorem site_518 :
    (sites.find? fun site => site.offset == 518) = some sites11[5] := rfl

@[local simp] private theorem site_522 :
    (sites.find? fun site => site.offset == 522) = some sites11[6] := rfl

@[local simp] private theorem site_526 :
    (sites.find? fun site => site.offset == 526) = some sites11[7] := rfl

@[local simp] private theorem site_530 :
    (sites.find? fun site => site.offset == 530) = some sites11[8] := rfl

@[local simp] private theorem site_534 :
    (sites.find? fun site => site.offset == 534) = some sites11[9] := rfl

@[local simp] private theorem site_538 :
    (sites.find? fun site => site.offset == 538) = some sites11[10] := rfl

@[local simp] private theorem site_540 :
    (sites.find? fun site => site.offset == 540) = some sites11[11] := rfl

@[local simp] private theorem site_542 :
    (sites.find? fun site => site.offset == 542) = some sites11[12] := rfl

private def thresholdObservation (after : List Nat × ScalarState) : Word × BitVec 5 :=
  (after.2.read (reg 5), (after.2.read (reg 17)).setWidth 5)

@[local simp] private theorem shift_left (word : Word) (amount : BitVec 6) :
    shiftResult .SLLI word amount = word <<< amount.toNat := by
  have packed : Sail.BitVec.extractLsb amount 5 0 = amount := by
    change amount.extractLsb' 0 6 = amount
    exact BitVec.extractLsb'_eq_self
  unfold shiftResult
  rw [show (LeanRV64D.Functions.log2_xlen - 1 : Int).toNat = 5 from rfl, packed]
  rfl

@[local simp] private theorem shift_right (word : Word) (amount : BitVec 6) :
    shiftResult .SRLI word amount = word >>> amount.toNat := by
  have packed : Sail.BitVec.extractLsb amount 5 0 = amount := by
    change amount.extractLsb' 0 6 = amount
    exact BitVec.extractLsb'_eq_self
  unfold shiftResult
  rw [show (LeanRV64D.Functions.log2_xlen - 1 : Int).toNat = 5 from rfl, packed]
  rfl

@[local simp] private theorem branch_unsigned_less (a b : Word) :
    branchTaken .BLTU a b = decide (a.toNat < b.toNat) := by
  simp [branchTaken, zopz0zI_u, Sail.BitVec.toNatInt]

@[local simp] private theorem branch_unsigned_at_least (a b : Word) :
    branchTaken .BGEU a b = decide (b.toNat ≤ a.toNat) := by
  simp [branchTaken, zopz0zKzJ_u, Sail.BitVec.toNatInt]

@[local simp] private theorem branch_signed_less (a b : Word) :
    branchTaken .BLT a b = decide (a.toInt < b.toInt) := rfl

private theorem ignore_prefix (offset : Nat) (tail : Option (List Nat × ScalarState)) :
    (tail.map fun after => (offset :: after.1, after.2)).map thresholdObservation =
      tail.map thresholdObservation := by
  cases tail <;> rfl

@[local simp] private theorem read_zero (s : ScalarState) : s.read (reg 0) = 0 := rfl

@[local simp] private theorem read_after (s : ScalarState) (i j : BitVec 5) (value : Word) :
    (s.write (reg i) value).read (reg j) =
      if j = 0#5 then 0 else if i = j then value else s.read (reg j) := by
  have isZero : ((reg j) == zreg) = (j == 0#5) := rfl
  have same : ((reg i) == (reg j)) = (i == j) := rfl
  simp only [ScalarState.read, ScalarState.write, isZero, same, beq_iff_eq]
  by_cases z : j = 0#5 <;> simp [z]

set_option maxHeartbeats 1000000 in
theorem cutoff_linked (s : ScalarState) (productNotNaN : isNaN (s.read (reg 5)) = false) :
    (runUntil sites 546 12 504 s).map thresholdObservation =
      some (cutoff (s.read (reg 5)) (s.read (reg 12)) ((s.read (reg 17)).setWidth 5)) := by
  let p1 := s.write (reg 6) (shiftResult .SLLI (s.read (reg 12)) 1)
  let p2 := p1.write (reg 6) (shiftResult .SRLI (p1.read (reg 6)) 1)
  let p3 := p2.write (reg 7) (immediateResult .ADDI (p2.read (reg 0)) 2047)
  let t := p3.write (reg 7) (shiftResult .SLLI (p3.read (reg 7)) 52)
  have first : scalarStep sites11[1] s = some (.offset 508, p1) := rfl
  have second : scalarStep sites11[2] p1 = some (.offset 512, p2) := rfl
  have third : scalarStep sites11[3] p2 = some (.offset 516, p3) := rfl
  have fourth : scalarStep sites11[4] p3 = some (.offset 518, t) := rfl
  have fifth : scalarStep sites11[5] t =
      some (.offset (if branchTaken .BLTU (t.read (reg 7)) (t.read (reg 6)) then 542 else 522), t) := rfl
  rw [runUntil_step (by decide) site_504 first, runUntil_step (by decide) site_508 second,
    runUntil_step (by decide) site_512 third, runUntil_step (by decide) site_516 fourth,
    runUntil_step (by decide) site_518 fifth]
  simp only [ignore_prefix]
  have compares : branchTaken .BLTU (t.read (reg 7)) (t.read (reg 6)) =
      decide (0x7ff0000000000000 < magnitude (s.read (reg 12))) := by
    rw [branch_unsigned_less]
    have rb : t.read (reg 7) = 0x7ff0000000000000 := by
      simp (config := { decide := true }) only [t, p3, read_after, read_zero, if_true, if_false]
    have ra : t.read (reg 6) = shiftResult .SRLI (shiftResult .SLLI (s.read (reg 12)) 1) 1 := rfl
    rw [rb, ra, shift_right, shift_left]
    change decide (0x7ff0000000000000 < ((s.read (reg 12) <<< (1 : Nat)) >>> (1 : Nat)).toNat) = _
    rw [magnitude_field]
  rw [compares]
  have nonNaN : ¬ 0x7ff0000000000000 < magnitude (s.read (reg 5)) := by
    rw [nan_magnitude] at productNotNaN
    exact of_decide_eq_false productNotNaN
  have productRead : t.read (reg 5) = s.read (reg 5) := rfl
  have thresholdRead : t.read (reg 12) = s.read (reg 12) := rfl
  have flagRead : t.read (reg 17) = s.read (reg 17) := rfl
  by_cases nan : 0x7ff0000000000000 < magnitude (s.read (reg 12))
  · simp only [if_pos (decide_eq_true nan)]
    let after := t.write (reg 17) (immediateResult .ORI (t.read (reg 17)) 16)
    have effect : scalarStep sites11[12] t = some (.offset 546, after) := rfl
    rw [runUntil_step (by decide) site_542 effect, ignore_prefix, runUntil_done]
    have productAfter : after.read (reg 5) = s.read (reg 5) := rfl
    have flagAfter : after.read (reg 17) = s.read (reg 17) ||| 16#64 := rfl
    have unordered : (decide (0x7ff0000000000000 < magnitude (s.read (reg 5))) ||
        decide (0x7ff0000000000000 < magnitude (s.read (reg 12)))) = true := by
      rw [decide_eq_true nan]
      exact Bool.or_true _
    rw [cutoff_magnitude, if_pos unordered]
    simp only [Option.map_some, thresholdObservation, productAfter, flagAfter, BitVec.setWidth_or]
    rfl
  · simp only [if_neg (fun h => nan (of_decide_eq_true h))]
    have effect : scalarStep sites11[6] t =
        some (.offset (if branchTaken .BLT (t.read (reg 12)) (t.read (reg 0)) then 546 else 526), t) := rfl
    rw [runUntil_step (by decide) site_522 effect, ignore_prefix, branch_signed_less, read_zero, thresholdRead,
      cutoff_magnitude]
    change (runUntil sites 546 6 (if decide ((s.read (reg 12)).toInt < 0) then 546 else 526) t).map
      thresholdObservation = _
    have ordered : ¬ (decide (0x7ff0000000000000 < magnitude (s.read (reg 5))) ||
        decide (0x7ff0000000000000 < magnitude (s.read (reg 12)))) = true := by
      rw [decide_eq_false nonNaN, decide_eq_false nan]
      decide
    rw [if_neg ordered]
    by_cases negative : (s.read (reg 12)).toInt < 0
    · simp only [if_pos (decide_eq_true negative), runUntil_done]
      simp only [Option.map_some, thresholdObservation, productRead, flagRead]
    · simp only [if_neg (fun h => negative (of_decide_eq_true h))]
      let u := t.write (reg 7) (shiftResult .SLLI (t.read (reg 5)) 1)
      let v := u.write (reg 7) (shiftResult .SRLI (u.read (reg 7)) 1)
      have left : scalarStep sites11[7] t = some (.offset 530, u) := rfl
      have right : scalarStep sites11[8] u = some (.offset 534, v) := rfl
      have cmp : scalarStep sites11[9] v =
          some (.offset (if branchTaken .BGEU (v.read (reg 7)) (v.read (reg 6)) then 546 else 538), v) := rfl
      have retained : (v.read (reg 7)).toNat = magnitude (s.read (reg 5)) := by
        have eval : v.read (reg 7) = shiftResult .SRLI (shiftResult .SLLI (s.read (reg 5)) 1) 1 := rfl
        rw [eval, shift_right, shift_left]
        exact magnitude_field _
      have thresholdBits : (v.read (reg 6)).toNat = magnitude (s.read (reg 12)) := by
        have eval : v.read (reg 6) = shiftResult .SRLI (shiftResult .SLLI (s.read (reg 12)) 1) 1 := rfl
        rw [eval, shift_right, shift_left]
        exact magnitude_field _
      rw [runUntil_step (by decide) site_526 left, runUntil_step (by decide) site_530 right,
        runUntil_step (by decide) site_534 cmp]
      simp only [ignore_prefix, branch_unsigned_at_least, retained, thresholdBits]
      have productV : v.read (reg 5) = s.read (reg 5) := rfl
      have flagsV : v.read (reg 17) = s.read (reg 17) := rfl
      by_cases keep : magnitude (s.read (reg 12)) ≤ magnitude (s.read (reg 5))
      · simp only [if_pos (decide_eq_true keep), runUntil_done]
        simp only [Option.map_some, thresholdObservation, productV, flagsV, if_pos keep]
      · simp only [if_neg (fun h => keep (of_decide_eq_true h))]
        let clear := v.write (reg 5) (immediateResult .ADDI (v.read (reg 0)) 0)
        have cleared : scalarStep sites11[10] v = some (.offset 540, clear) := rfl
        have jump : scalarStep sites11[11] clear = some (.offset 546, clear) := rfl
        rw [runUntil_step (by decide) site_538 cleared, runUntil_step (by decide) site_540 jump]
        simp only [ignore_prefix, runUntil_done]
        have clearProduct : clear.read (reg 5) = 0#64 := rfl
        have clearFlags : clear.read (reg 17) = s.read (reg 17) := rfl
        simp only [Option.map_some, thresholdObservation, clearProduct, clearFlags, if_neg keep]
        rfl

end Libp2p.Decay.RISCV64
