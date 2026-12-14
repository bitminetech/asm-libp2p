import Proofs.BehaviourPenaltyRISCV64Normalize
import Proofs.BehaviourPenaltyUnits

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def countRounding (x : Word) : Word :=
  let q := x >>> (11 : Nat)
  let r := x &&& 2047#64
  q + ((r + 1023#64 + (q &&& 1#64)) >>> (11 : Nat))

theorem count_round_value (x : Word) :
    (countRounding x).toNat = (nearest x.toNat 11).1 := by
  let q := x >>> (11 : Nat)
  let r := x &&& 2047#64
  have aq : q.toNat = x.toNat / 2048 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ar : r.toNat = x.toNat % 2048 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 11
  have odd : (q &&& 1#64).toNat = q.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  have cap := x.isLt
  have z : (r + 1023#64 + (q &&& 1#64)).toNat = r.toNat + 1023 + q.toNat % 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, odd]
    change (((r.toNat + 1023) % 18446744073709551616) + q.toNat % 2) % 18446744073709551616 = _
    rw [Nat.mod_eq_of_lt (by omega : r.toNat + 1023 < 18446744073709551616),
      Nat.mod_eq_of_lt (by omega : r.toNat + 1023 + q.toNat % 2 < 18446744073709551616)]
  have zq : ((r + 1023#64 + (q &&& 1#64)) >>> (11 : Nat)).toNat =
      (r.toNat + 1023 + q.toNat % 2) / 2048 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, z]
  change (q + ((r + 1023#64 + (q &&& 1#64)) >>> (11 : Nat))).toNat = _
  rw [BitVec.toNat_add, zq, aq, ar]
  rw [Nat.mod_eq_of_lt (by omega : x.toNat / 2048 +
      (x.toNat % 2048 + 1023 + x.toNat / 2048 % 2) / 2048 < 18446744073709551616)]
  have result := quotient_half (x.toNat / 2048) (x.toNat % 2048) 2048 (by decide)
    (by decide) (Nat.mod_lt _ (by decide))
  change x.toNat / 2048 + (x.toNat % 2048 + 1023 + x.toNat / 2048 % 2) / 2048 = _
  rw [result]
  rfl

private theorem shifted_quotient (x : Word) : (x >>> (53 : Nat)).toNat = x.toNat / 2^53 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

def countAfter (s : ScalarState) : ScalarState :=
  let x := s.read (.Regidx 11)
  let q := countRounding x
  let r := x &&& 2047#64
  let flag := zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 r))
  let carry := q >>> (53 : Nat)
  let t := (((s.write (.Regidx 17) q).write (.Regidx 5) carry).write (.Regidx 6)
    ((x >>> (11 : Nat)) &&& 1#64)).write (.Regidx 12) (s.read (.Regidx 12) ||| flag)
  if carry = 0 then t
  else (t.write (.Regidx 17) (q >>> (1 : Nat))).write (.Regidx 16) (s.read (.Regidx 16) + 1)

/-- The exact linked count-quantization block, including both carry paths. -/
theorem count_round_path (s : ScalarState) (fuel : Nat) :
    let q := countRounding (s.read (.Regidx 11))
    ∃ after, runUntil 130 (fuel+13) 84 s =
      some ([84, 88, 92, 96, 100, 104, 108, 110, 114, 116, 120] ++
        (if q >>> (53 : Nat) = 0 then [] else [124, 128]), after) ∧
      after.read (.Regidx 17) = (countAfter s).read (.Regidx 17) ∧
      after.read (.Regidx 16) = (countAfter s).read (.Regidx 16) ∧
      after.read (.Regidx 12) = (countAfter s).read (.Regidx 12) ∧
      after.read (.Regidx 13) = s.read (.Regidx 13) ∧
      after.read (.Regidx 14) = s.read (.Regidx 14) ∧
      after.read (.Regidx 15) = s.read (.Regidx 15) ∧
      after.read (.Regidx 31) = s.read (.Regidx 31) := by
  dsimp only
  let x := s.read (.Regidx 11)
  let q := x >>> (11 : Nat)
  let r := x &&& 2047#64
  let flag := zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 r))
  let parity := q &&& 1#64
  let sum := r + 1023#64 + parity
  let rounded := countRounding x
  let carry := rounded >>> (53 : Nat)
  let s1 := s.write (.Regidx 17) q
  let s2 := s1.write (.Regidx 5) r
  let s3 := s2.write (.Regidx 6) flag
  let s4 := s3.write (.Regidx 12) (s.read (.Regidx 12) ||| flag)
  let s5 := s4.write (.Regidx 6) parity
  let s6 := s5.write (.Regidx 5) (r + 1023#64)
  let s7 := s6.write (.Regidx 5) sum
  let s8 := s7.write (.Regidx 5) (sum >>> (11 : Nat))
  let s9 := s8.write (.Regidx 17) rounded
  let s10 := s9.write (.Regidx 5) carry
  let s11 := s10.write (.Regidx 17) (rounded >>> (1 : Nat))
  let s12 := s11.write (.Regidx 16) (s.read (.Regidx 16) + 1)
  let at84 := scalarSites[28]'(by decide +kernel)
  have fetch84 : siteAt 84 = some at84 := rfl
  let at88 := scalarSites[29]'(by decide +kernel)
  have fetch88 : siteAt 88 = some at88 := rfl
  let at92 := scalarSites[30]'(by decide +kernel)
  have fetch92 : siteAt 92 = some at92 := rfl
  let at96 := scalarSites[31]'(by decide +kernel)
  have fetch96 : siteAt 96 = some at96 := rfl
  let at100 := scalarSites[32]'(by decide +kernel)
  have fetch100 : siteAt 100 = some at100 := rfl
  let at104 := scalarSites[33]'(by decide +kernel)
  have fetch104 : siteAt 104 = some at104 := rfl
  let at108 := scalarSites[34]'(by decide +kernel)
  have fetch108 : siteAt 108 = some at108 := rfl
  let at110 := scalarSites[35]'(by decide +kernel)
  have fetch110 : siteAt 110 = some at110 := rfl
  let at114 := scalarSites[36]'(by decide +kernel)
  have fetch114 : siteAt 114 = some at114 := rfl
  let at116 := scalarSites[37]'(by decide +kernel)
  have fetch116 : siteAt 116 = some at116 := rfl
  let at120 := scalarSites[38]'(by decide +kernel)
  have fetch120 : siteAt 120 = some at120 := rfl
  let at124 := scalarSites[39]'(by decide +kernel)
  have fetch124 : siteAt 124 = some at124 := rfl
  let at128 := scalarSites[40]'(by decide +kernel)
  have fetch128 : siteAt 128 = some at128 := rfl
  have step84 : scalarStep at84 s = some (.offset 88, s1) := rfl
  have step88 : scalarStep at88 s1 = some (.offset 92, s2) := rfl
  have step92 : scalarStep at92 s2 = some (.offset 96, s3) := rfl
  have step96 : scalarStep at96 s3 = some (.offset 100, s4) := rfl
  have step100 : scalarStep at100 s4 = some (.offset 104, s5) := rfl
  have step104 : scalarStep at104 s5 = some (.offset 108, s6) := rfl
  have step108 : scalarStep at108 s6 = some (.offset 110, s7) := rfl
  have step110 : scalarStep at110 s7 = some (.offset 114, s8) := rfl
  have step114 : scalarStep at114 s8 = some (.offset 116, s9) := rfl
  have step116 : scalarStep at116 s9 = some (.offset 120, s10) := rfl
  have step120 : scalarStep at120 s10 =
      some (.offset (if carry == 0 then 130 else 124), s10) := rfl
  have step124 : scalarStep at124 s10 = some (.offset 128, s11) := rfl
  have step128 : scalarStep at128 s11 = some (.offset 130, s12) := rfl
  rw [runUntil_step (by decide) fetch84 step84, runUntil_step (by decide) fetch88 step88,
    runUntil_step (by decide) fetch92 step92, runUntil_step (by decide) fetch96 step96,
    runUntil_step (by decide) fetch100 step100, runUntil_step (by decide) fetch104 step104,
    runUntil_step (by decide) fetch108 step108, runUntil_step (by decide) fetch110 step110,
    runUntil_step (by decide) fetch114 step114, runUntil_step (by decide) fetch116 step116]
  by_cases h : carry = 0
  · rw [if_pos (beq_iff_eq.mpr h)] at step120
    rw [runUntil_step (by decide) fetch120 step120, runUntil_done]
    refine ⟨s10, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · rw [if_pos h]
      rfl
    all_goals
      unfold countAfter
      dsimp only
      rw [if_pos h]
      rfl
  · rw [if_neg (fun a => h (beq_iff_eq.mp a))] at step120
    rw [runUntil_step (by decide) fetch120 step120, runUntil_step (by decide) fetch124 step124,
      runUntil_step (by decide) fetch128 step128, runUntil_done]
    refine ⟨s12, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · rw [if_neg h]
      rfl
    all_goals
      unfold countAfter
      dsimp only
      rw [if_neg h]
      rfl

theorem count_fields (count : Word) (nz : count.toNat ≠ 0) (normalized : ScalarState)
    (value : (normalized.read (.Regidx 11)).toNat = count.toNat * 2^(63-count.toNat.log2))
    (power : (normalized.read (.Regidx 16)).toNat = 1023 + count.toNat.log2) :
    let after := countAfter normalized
    let ref := roundedCount count
    let e := exponent ref.1
    1023 ≤ e ∧ e ≤ 1087 ∧
    (after.read (.Regidx 16)).toNat = e ∧
    (after.read (.Regidx 17)).toNat = 2^52 + fraction ref.1 ∧
    after.read (.Regidx 12) = normalized.read (.Regidx 12) |||
      (if ref.2.inexact then 1#64 else 0) := by
  dsimp only
  let x := normalized.read (.Regidx 11)
  let rounded := countRounding x
  let q := (countSignificand count.toNat).1
  let ix := (countSignificand count.toNat).2
  have qEq : rounded.toNat = q := by
    rw [count_round_value, value, ← normalizedCount nz, scaledCountSignificand nz]
  have prec : 2^52 ≤ q ∧ q ≤ 2^53 := countPrecision nz
  have top : count.toNat.log2 < 64 := (Nat.log2_lt nz).2 count.isLt
  have carry : (rounded >>> (53 : Nat)) = 0#64 ↔ q ≠ 2^53 := by
    constructor <;> intro h
    · have shift := congrArg BitVec.toNat h
      rw [shifted_quotient, qEq] at shift
      intro eq
      rw [eq] at shift
      contradiction
    · apply BitVec.eq_of_toNat_eq
      rw [shifted_quotient, qEq]
      exact Nat.div_eq_of_lt (by omega)
  let e := 1022 + count.toNat.log2 + if q = 2^53 then 2 else 1
  let f := (if q = 2^53 then q / 2 else q) - 2^52
  have eBound : 1023 ≤ e ∧ e ≤ 1087 := by dsimp [e]; split <;> omega
  have fBound : f < 2^52 := by dsimp [f]; split <;> omega
  have numeric : roundedCount count = (encode false e f, {inexact := ix}) := by
    have raw := countValue nz
    cases countSignificand count.toNat
    exact raw
  have shape := encode_positive e f (by omega) fBound
  rw [numeric, shape.2.1, shape.2.2]
  refine ⟨eBound.1, eBound.2, ?_, ?_, ?_⟩
  · unfold countAfter
    dsimp only
    split
    · rename_i noCarry
      have h := carry.mp noCarry
      change (normalized.read (.Regidx 16)).toNat = e
      rw [power]
      dsimp only [e]
      rw [if_neg h]
      omega
    · rename_i yesCarry
      have h : q = 2^53 := Classical.byContradiction (fun no => yesCarry (carry.mpr no))
      change (normalized.read (.Regidx 16) + 1).toNat = e
      rw [BitVec.toNat_add, power]
      dsimp only [e]
      rw [if_pos h]
      change (1023 + count.toNat.log2 + 1) % 18446744073709551616 = _
      omega
  · unfold countAfter
    dsimp only
    split
    · rename_i noCarry
      have h := carry.mp noCarry
      change rounded.toNat = 2^52 + f
      rw [qEq]
      dsimp only [f]
      rw [if_neg h]
      omega
    · rename_i yesCarry
      have h : q = 2^53 := Classical.byContradiction (fun no => yesCarry (carry.mpr no))
      change (rounded >>> (1 : Nat)).toNat = 2^52 + f
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, qEq]
      dsimp only [f]
      rw [if_pos h]
      omega
  · have precision : ix = ((x.toNat % 2048) != 0) := by
      have lifted := congrArg Prod.snd ((normalizedCount nz).symm.trans (scaledCountSignificand nz))
      change _ = ix at lifted
      rw [← value] at lifted
      exact lifted.symm
    have mask : (x &&& 2047#64).toNat = x.toNat % 2048 := by
      rw [BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod x.toNat 11
    have bit : zopz0zI_u 0 (x &&& 2047#64) = ix := by
      apply Bool.eq_iff_iff.mpr
      change decide (0 < Int.ofNat (x &&& 2047#64).toNat) = true ↔ _
      rw [decide_eq_true_eq]
      have pos : 0 < Int.ofNat (x &&& 2047#64).toNat ↔ 0 < (x &&& 2047#64).toNat := Int.natCast_pos
      rw [pos, mask, precision, bne_iff_ne]
      omega
    have flag : zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 (x &&& 2047#64))) =
        if ix then 1#64 else 0 := by
      rw [bit]
      cases ix <;> rfl
    unfold countAfter
    dsimp only
    split <;> change normalized.read (.Regidx 12) |||
      zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 (x &&& 2047#64))) = _ <;> rw [flag]

end Libp2p.BehaviourPenalty.RISCV64
