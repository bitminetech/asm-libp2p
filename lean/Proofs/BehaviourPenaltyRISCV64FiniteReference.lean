import Proofs.BehaviourPenaltyRISCV64FinitePath
import Proofs.BehaviourPenaltyRISCV64Fields
import Proofs.BehaviourPenaltyRISCV64Sort
import Proofs.BehaviourPenaltyUnits

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D

private def effective (x : Word) : Nat := if exponent x = 0 then 1 else exponent x
private def significand (x : Word) : Nat := if exponent x = 0 then fraction x else 2^52 + fraction x

private theorem units_effective (x : Word) : units x = significand x * 2^(effective x-1) := by
  unfold units significand effective
  split <;> simp_all

private theorem sig_bound (x : Word) : significand x < 2^53 := by
  have h : fraction x < 2^52 := Nat.mod_lt _ (by decide)
  unfold significand
  split <;> omega

private theorem read_sig (x : Word) :
    (if counterExponent x = 0 then (counterMagnitude x <<< (12 : Nat)) >>> (12 : Nat)
      else ((counterMagnitude x <<< (12 : Nat)) >>> (12 : Nat)) ||| (1#64 <<< (52 : Nat))).toNat =
      significand x := by
  have zero : counterExponent x = 0 ↔ exponent x = 0 := by
    rw [← BitVec.toNat_inj, exponent_word]
    rfl
  by_cases sub : exponent x = 0
  · rw [if_pos (zero.mpr sub), fraction_word]
    exact (if_pos sub).symm
  · rw [if_neg (fun ez => sub (zero.mp ez)), BitVec.toNat_or, fraction_word]
    change fraction x ||| 2^52 = significand x
    have h : fraction x < 2^52 := Nat.mod_lt _ (by decide)
    have bits : 2^52 ||| fraction x = 2^52 + fraction x := (Nat.two_pow_add_eq_or_of_lt h 1).symm
    rw [Nat.or_comm, bits]
    exact (if_neg sub).symm

private theorem effective_word (x : Word) :
    (if counterExponent x = 0 then 1 else counterExponent x).toNat = effective x := by
  have zero : counterExponent x = 0 ↔ exponent x = 0 := by
    rw [← BitVec.toNat_inj, exponent_word]
    rfl
  by_cases h : exponent x = 0
  · rw [if_pos (zero.mpr h)]
    exact (if_pos h).symm
  · rw [if_neg (fun hz => h (zero.mp hz)), exponent_word]
    exact (if_neg h).symm

private theorem sign_word (x : Word) : x >>> (63 : Nat) = if sign x then 1#64 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have bound := x.isLt
  unfold sign
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
  · change x.toNat / 2^63 = 1
    omega
  · change x.toNat / 2^63 = 0
    omega

private theorem flags_finite (old inc : Word) (h : exponent old < 2047) :
    addCount .riscv64 old inc =
      roundUnits (decide (signedUnits old + Int.ofNat (units inc) < 0))
        (signedUnits old + Int.ofNat (units inc)).natAbs := by
  have u : (exponent old == 2047) = false := by apply beq_eq_false_iff_ne.mpr; omega
  simp [addCount, isNaN, isInfinity, u]

private theorem natAbs_nat (n : Nat) : (Int.ofNat n).natAbs = n := rfl

set_option exponentiation.threshold 2100 in
private theorem finite_sum_safe (old inc : Word) (h : exponent old < 2047)
    (hinc : exponent inc ≤ 1087) :
    let z := signedUnits old + Int.ofNat (units inc)
    (roundUnits (z < 0) z.natAbs).2.overflow = false := by
  dsimp only
  apply roundUnits_below_overflow
  have first : units old ≤ (2^53-1) * 2^2045 := by
    have b := sig_bound old
    rw [units_effective]
    unfold effective
    split <;> rename_i j <;>
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have second : units inc < 2^2044 := by
    have b := sig_bound inc
    rw [units_effective]
    have exp : effective inc - 1 ≤ 1086 := by unfold effective; split <;> omega
    calc
      significand inc * 2^(effective inc-1) < 2^53 * 2^(effective inc-1) :=
        Nat.mul_lt_mul_of_pos_right b (Nat.two_pow_pos _)
      _ = 2^(53 + (effective inc-1)) := (Nat.pow_add ..).symm
      _ ≤ 2^2044 := Nat.pow_le_pow_right (by decide) (by omega)
  have ab : (signedUnits old + Int.ofNat (units inc)).natAbs ≤ units old + units inc := by
    have ha : (signedUnits old).natAbs = units old := by unfold signedUnits; split <;> simp
    have hb := Int.natAbs_add_le (signedUnits old) (Int.ofNat (units inc))
    simpa only [ha, natAbs_nat] using hb
  exact Nat.lt_of_le_of_lt ab (Nat.add_lt_add_of_le_of_lt first second)

private theorem signed_magnitude (x y : Nat) (subtract swap : Bool)
    (ord : if swap then x ≤ y else y ≤ x) :
    let z := (if subtract then -(Int.ofNat x) else Int.ofNat x) + Int.ofNat y
    let exact := if swap then magnitude subtract y x else magnitude subtract x y
    let neg := if swap then false else subtract
    (decide (z < 0)) = (neg && exact != 0) ∧ z.natAbs = exact := by
  dsimp only
  cases subtract <;> cases swap <;> simp only [magnitude, if_true, if_false, Bool.false_eq_true] at ord ⊢
  · change (decide (Int.ofNat x + Int.ofNat y < 0)) = false ∧ _
    have plus : Int.ofNat x + Int.ofNat y = Int.ofNat (x+y) := rfl
    rw [plus, natAbs_nat]
    simp <;> omega
  · change (decide (Int.ofNat x + Int.ofNat y < 0)) = false ∧ _
    have plus : Int.ofNat x + Int.ofNat y = Int.ofNat (x+y) := rfl
    rw [plus, natAbs_nat, Nat.add_comm x y]
    simp <;> omega
  · have zz : -(Int.ofNat x) + Int.ofNat y = -(Int.ofNat (x-y)) := by
      change - (x : Int) + (y : Int) = - ((x-y : Nat) : Int)
      rw [Int.ofNat_sub ord]
      omega
    rw [zz, Int.natAbs_neg, natAbs_nat, Bool.true_and]
    apply And.intro _ rfl
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, bne_iff_ne]
    change -((x-y : Nat) : Int) < 0 ↔ x-y ≠ 0
    omega
  · have zz : -(Int.ofNat x) + Int.ofNat y = Int.ofNat (y-x) := by
      change - (x : Int) + (y : Int) = ((y-x : Nat) : Int)
      rw [Int.ofNat_sub ord]
      omega
    rw [zz, natAbs_nat, Bool.false_and]
    simp

theorem finite_reference_path (s : ScalarState) (old inc : Word)
    (val : s.read (.Regidx 13) = old) (mag : s.read (.Regidx 14) = counterMagnitude old)
    (oldExp : s.read (.Regidx 15) = counterExponent old)
    (eInc : (s.read (.Regidx 16)).toNat = exponent inc)
    (mInc : (s.read (.Regidx 17)).toNat = 2^52 + fraction inc)
    (finite : exponent old < 2047) (wide : 1023 ≤ exponent inc) (incMax : exponent inc ≤ 1087)
    (normal : s.read (.Regidx 31) = 0) :
    let ref := addCount .riscv64 old inc
    ∃ fuel out path, fuel ≤ 328 ∧ runUntil 332 fuel 130 s = some (path,out) ∧
      out.read (.Regidx 13) = ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) ∧
      ref.2.invalid = false ∧ ref.2.overflow = false := by
  dsimp only
  let exOld := effective old
  let sgOld := significand old
  let exInc := exponent inc
  let sgInc := 2^52 + fraction inc
  have oldPositive : 0 < exOld := by unfold exOld effective; split <;> omega
  have oldSmall : exOld ≤ 2046 := by unfold exOld effective; split <;> omega
  have incPositive : 0 < exInc := by omega
  have incSig : sgInc < 2^53 := by have h : fraction inc < 2^52 := Nat.mod_lt _ (by decide); unfold sgInc; omega
  have incLarge : 2^52 ≤ sgInc := by simp [sgInc]
  have oldSig := sig_bound old
  have oldLarge (h : exInc ≤ exOld) : 2^52 ≤ sgOld := by
    have ne : exponent old ≠ 0 := by
      intro zero
      have eo : exOld = 1 := if_pos zero
      omega
    have he : sgOld = 2^52 + fraction old := if_neg ne
    rw [he]; omega
  let swap := decide (exOld < exInc ∨ (exOld = exInc ∧ sgOld < sgInc))
  let hi := if swap then exInc else exOld
  let lo := if swap then exOld else exInc
  let a := if swap then sgInc else sgOld
  let b := if swap then sgOld else sgInc
  let neg := if swap then false else sign old
  have bounds : lo ≤ hi ∧ 0 < lo ∧ 1023 ≤ hi ∧ hi ≤ 2046 ∧
      2^52 ≤ a ∧ a < 2^53 ∧ b < 2^53 ∧ (hi=lo → b≤a) := by
    by_cases hs : exOld < exInc ∨ (exOld = exInc ∧ sgOld < sgInc)
    · have sel : swap = true := decide_eq_true hs
      simp only [hi,lo,a,b,sel,if_true]
      exact ⟨by omega, oldPositive, wide, by omega, incLarge, incSig, oldSig, by omega⟩
    · have sel : swap = false := decide_eq_false hs
      simp only [hi,lo,a,b,sel,if_false, Bool.false_eq_true]
      exact ⟨by omega, incPositive, by omega, oldSmall, oldLarge (by omega), oldSig, incSig, by omega⟩
  obtain ⟨ord, live, hlow, hhi, low, high, high' , tie⟩ := bounds
  obtain ⟨stage, path, exec, safe, h15,h16,h6,h17,h28,h7,h12⟩ := sort_path s 0 normal
  have sortedFields :
      (stage.read (.Regidx 15)).toNat = hi ∧ (stage.read (.Regidx 16)).toNat = lo ∧
      (stage.read (.Regidx 6)).toNat = a ∧ (stage.read (.Regidx 17)).toNat = b ∧
      stage.read (.Regidx 28) = (if neg then 1#64 else 0) ∧
      stage.read (.Regidx 7) = (if sign old then 1#64 else 0) := by
    rw [val, sign_word] at h7 h28
    rw [oldExp, mag] at h15 h16 h6 h17 h28
    let ea := if counterExponent old = 0 then 1 else counterExponent old
    let sa := if counterExponent old = 0 then (counterMagnitude old <<< (12 : Nat)) >>> (12 : Nat)
      else ((counterMagnitude old <<< (12 : Nat)) >>> (12 : Nat)) ||| (1#64 <<< (52 : Nat))
    let cond := ea.toNat < (s.read (.Regidx 16)).toNat ∨
      (ea = s.read (.Regidx 16) ∧ sa.toNat < (s.read (.Regidx 17)).toNat)
    have condEq : cond ↔ exOld < exInc ∨ (exOld = exInc ∧ sgOld < sgInc) := by
      unfold cond
      rw [← BitVec.toNat_inj (x := ea), effective_word, read_sig, eInc, mInc]
    by_cases hc : cond
    · have hx := condEq.mp hc
      have r : swap = true := decide_eq_true hx
      have B : (stage.read (.Regidx 15)).toNat = (s.read (.Regidx 16)).toNat :=
        congrArg BitVec.toNat (h15.trans (if_pos hc))
      have C : (stage.read (.Regidx 16)).toNat = ea.toNat :=
        congrArg BitVec.toNat (h16.trans (if_pos hc))
      have D : (stage.read (.Regidx 6)).toNat = (s.read (.Regidx 17)).toNat :=
        congrArg BitVec.toNat (h6.trans (if_pos hc))
      have E : (stage.read (.Regidx 17)).toNat = sa.toNat :=
        congrArg BitVec.toNat (h17.trans (if_pos hc))
      simp only [hi,lo,a,b,neg,r,if_true]
      exact ⟨B.trans eInc, C.trans (effective_word old), D.trans mInc, E.trans (read_sig old),
        h28.trans (if_pos hc), h7⟩
    · have hx := fun hb => hc (condEq.mpr hb)
      have r : swap = false := decide_eq_false hx
      have B : (stage.read (.Regidx 15)).toNat = ea.toNat :=
        congrArg BitVec.toNat (h15.trans (if_neg hc))
      have C : (stage.read (.Regidx 16)).toNat = (s.read (.Regidx 16)).toNat :=
        congrArg BitVec.toNat (h16.trans (if_neg hc))
      have D : (stage.read (.Regidx 6)).toNat = sa.toNat :=
        congrArg BitVec.toNat (h6.trans (if_neg hc))
      have E : (stage.read (.Regidx 17)).toNat = (s.read (.Regidx 17)).toNat :=
        congrArg BitVec.toNat (h17.trans (if_neg hc))
      simp only [hi,lo,a,b,neg,r,if_false,Bool.false_eq_true]
      exact ⟨B.trans (effective_word old), C.trans eInc, D.trans (read_sig old), E.trans mInc,
        h28.trans (if_neg hc), h7⟩
  obtain ⟨eHi,eLo,mHi,mLo,sg,sub⟩ := sortedFields
  let z := signedUnits old + Int.ofNat (units inc)
  let raw := magnitude (sign old) (a * 2^(hi-1)) (b * 2^(lo-1))
  have sem : (decide (z < 0)) = (neg && raw != 0) ∧ z.natAbs = raw := by
    have mult := scales_order a b hi lo ord live low high' tie
    have incUnits : units inc = sgInc * 2^(exInc-1) := by
      unfold units
      rw [if_neg (by omega : exponent inc ≠ 0)]
    have oldUnits : units old = sgOld * 2^(exOld-1) := units_effective old
    have w := signed_magnitude (units old) (units inc) (sign old) swap (by
      cases eq : swap
      · simpa only [hi,lo,a,b,eq,if_false,Bool.false_eq_true,← oldUnits,← incUnits] using mult
      · simpa only [hi,lo,a,b,eq,if_true,← oldUnits,← incUnits] using mult)
    cases hs : swap <;>
      simpa only [z, signedUnits, raw, neg, hi,lo,a,b,hs, if_false,Bool.false_eq_true,if_true,← oldUnits,← incUnits] using w
  have fin := finite_sum_safe old inc finite incMax
  change (roundUnits (z < 0) z.natAbs).2.overflow = false at fin
  have ref := flags_finite old inc finite
  change addCount .riscv64 old inc = roundUnits (z < 0) z.natAbs at ref
  rw [sem.1, sem.2] at fin ref
  have nonnegative (h : sign old = false) : neg = false := by unfold neg; split <;> simp [h]
  obtain ⟨fuel, final, finish, bound, edge, word, flag⟩ :=
    finite_path stage hi lo a b neg (sign old) eHi eLo mHi mLo sg sub nonnegative
      ord live hlow hhi low high high' tie fin
  have valid : (roundUnits (neg && raw != 0) raw).2.invalid = false := by
    unfold roundUnits
    split
    · rfl
    · dsimp
      split <;> split <;> rfl
  rw [ref]
  exact ⟨20+fuel, final, _, by omega, runUntil_compose exec edge safe, word, flag.trans (congrArg (· ||| _) h12), valid, fin⟩

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.finite_reference_path
