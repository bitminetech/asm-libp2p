import Proofs.DecayRISCV64Tininess
import Proofs.DecayRISCV64Segments

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private def bit (b : Bool) : Word := if b then 1 else 0

private theorem sticky_bit (word : Word) :
    registerResult .SLTU (0#64) word = bit (word != 0) := by
  change ((zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 word))) : Word) = _
  have test : zopz0zI_u (0 : Word) word = (word != 0) := by
    have compare : zopz0zI_u (0 : Word) word = decide (0 < word.toNat) := by
      simp [zopz0zI_u, Sail.BitVec.toNatInt]
    rw [compare]
    by_cases zero : word = 0#64
    · rw [zero]
      rfl
    · have not0 : word.toNat ≠ 0 := fun v => zero (BitVec.eq_of_toNat_eq v)
      have pos : 0 < word.toNat := Nat.pos_of_ne_zero not0
      rw [decide_eq_true pos]
      exact (bne_iff_ne.mpr (show word ≠ (0 : Word) from zero)).symm
  rw [test]
  cases (word != 0) <;> rfl

private theorem low_bit (word : Word) :
    immediateResult .ANDI word 1 = bit (word.toNat % 2 == 1) := by
  by_cases odd : word.toNat % 2 = 1
  · rw [show (word.toNat % 2 == 1) = true from beq_iff_eq.mpr odd]
    apply BitVec.eq_of_toNat_eq
    change (word &&& 1#64).toNat = 1
    rw [BitVec.toNat_and]
    change word.toNat &&& 1 = 1
    rwa [Nat.and_one_is_mod]
  · rw [show (word.toNat % 2 == 1) = false from beq_eq_false_iff_ne.mpr odd]
    apply BitVec.eq_of_toNat_eq
    change (word &&& 1#64).toNat = 0
    rw [BitVec.toNat_and]
    change word.toNat &&& 1 = 0
    rw [Nat.and_one_is_mod]
    omega

private theorem bit_or (a b : Bool) : bit a ||| bit b = bit (a || b) := by
  cases a <;> cases b <;> rfl

private theorem bit_and (a b : Bool) : bit a &&& bit b = bit (a && b) := by
  cases a <;> cases b <;> rfl

set_option maxRecDepth 4096 in
theorem round_bits_linked (s : ScalarState) (guard : Bool) (guardRead : s.read (r 29) = bit guard) :
    let sticky := s.read (r 6) != 0
    let increment := guard && (sticky || (s.read (r 5)).toNat % 2 == 1)
    ∃ t, runUntil sites 356 6 334 s = some ([334,338,342,346,350,354], t) ∧
      t.read (r 5) = s.read (r 5) + bit increment ∧
      t.read (r 17) = bit (guard || sticky) ∧
      t.read (r 6) = bit increment ∧
      t.read (r 7) = s.read (r 7) ∧ t.read (r 12) = s.read (r 12) ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let s1 := s.write (r 6) (registerResult .SLTU (0#64) (s.read (r 6)))
  let s2 := s1.write (r 17) (registerResult .OR (s1.read (r 6)) (s1.read (r 29)))
  let s3 := s2.write (r 31) (immediateResult .ANDI (s2.read (r 5)) 1)
  let s4 := s3.write (r 6) (registerResult .OR (s3.read (r 6)) (s3.read (r 31)))
  let s5 := s4.write (r 6) (registerResult .AND (s4.read (r 6)) (s4.read (r 29)))
  let t := s5.write (r 5) (registerResult .ADD (s5.read (r 5)) (s5.read (r 6)))
  have f334 : sites.find? (fun x => x.offset == 334) = some sites7[4] := rfl
  have f338 : sites.find? (fun x => x.offset == 338) = some sites7[5] := rfl
  have f342 : sites.find? (fun x => x.offset == 342) = some sites7[6] := rfl
  have f346 : sites.find? (fun x => x.offset == 346) = some sites7[7] := rfl
  have f350 : sites.find? (fun x => x.offset == 350) = some sites7[8] := rfl
  have f354 : sites.find? (fun x => x.offset == 354) = some sites7[9] := rfl
  have a334 : scalarStep sites7[4] s = some (.offset 338, s1) := rfl
  have a338 : scalarStep sites7[5] s1 = some (.offset 342, s2) := rfl
  have a342 : scalarStep sites7[6] s2 = some (.offset 346, s3) := rfl
  have a346 : scalarStep sites7[7] s3 = some (.offset 350, s4) := rfl
  have a350 : scalarStep sites7[8] s4 = some (.offset 354, s5) := rfl
  have a354 : scalarStep sites7[9] s5 = some (.offset 356, t) := rfl
  dsimp only
  refine ⟨t, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · rw [runUntil_step (by decide) f334 a334, runUntil_step (by decide) f338 a338,
      runUntil_step (by decide) f342 a342, runUntil_step (by decide) f346 a346,
      runUntil_step (by decide) f350 a350, runUntil_step (by decide) f354 a354, runUntil_done]
    rfl
  · change s.read (r 5) + (((registerResult .SLTU (0#64) (s.read (r 6))) |||
      (immediateResult .ANDI (s.read (r 5)) 1)) &&& s.read (r 29)) = _
    rw [sticky_bit, low_bit, guardRead, bit_or, bit_and, Bool.and_comm]
  · change registerResult .SLTU (0#64) (s.read (r 6)) ||| s.read (r 29) = _
    rw [sticky_bit, guardRead, bit_or, Bool.or_comm]
  · change (((registerResult .SLTU (0#64) (s.read (r 6))) |||
      (immediateResult .ANDI (s.read (r 5)) 1)) &&& s.read (r 29)) = _
    rw [sticky_bit, low_bit, guardRead, bit_or, bit_and, Bool.and_comm]

theorem round_shifted_reference (high low : Word) (distance : Nat)
    (positive : 0 < distance) (bound : distance ≤ 128)
    (retainedBound : (high ++ low).toNat / 2^distance + 1 < 2^64) :
    let shifted := exactShift high low distance
    let up := shifted.guard && (shifted.sticky || shifted.kept.toNat % 2 == 1)
    ((shifted.kept + bit up).toNat, shifted.guard || shifted.sticky) =
      round (high ++ low).toNat (Int.ofNat distance) := by
  let coeff := (high ++ low).toNat
  let shifted := exactShift high low distance
  have parts : coeff = high.toNat * 2^64 + low.toNat := by
    rw [show coeff = (high ++ low).toNat from rfl, BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]
  have limits : coeff / 2^distance + 1 < 2^64 := retainedBound
  have quotient : shifted.kept.toNat = coeff / 2^distance := by
    rw [show shifted = exactShift high low distance from rfl, kept_value, ← parts]
    exact Nat.mod_eq_of_lt (by omega)
  have wider : 2^(distance - 1) ∣ 2^distance := by
    rw [show distance = (distance - 1) + 1 by omega, Nat.pow_add]
    exact Nat.dvd_mul_right _ _
  have guard := guard_value high low distance positive bound
  have sticky := sticky_value high low distance positive bound
  have smaller : coeff % 2^distance % 2^(distance - 1) = coeff % 2^(distance - 1) :=
    Nat.mod_mod_of_dvd _ wider
  have bitNat (b : Bool) : (bit b).toNat = if b then 1 else 0 := by cases b <;> rfl
  dsimp only
  rw [show exactShift high low distance = shifted from rfl, BitVec.toNat_add, bitNat, quotient]
  have fits (choice : Bool) : coeff / 2^distance + (if choice then 1 else 0) < 2^64 := by
    cases choice
    · change coeff / 2^distance + 0 < 2^64
      omega
    · exact limits
  rw [Nat.mod_eq_of_lt (fits _), guard, sticky]
  change _ = round coeff _
  rw [← smaller]
  exact round_guard_sticky coeff distance positive

end Libp2p.Decay.RISCV64
