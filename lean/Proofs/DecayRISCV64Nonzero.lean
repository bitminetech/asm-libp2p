import Proofs.DecayRISCV64Finite
import Proofs.DecayRISCV64RoundMath

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem word_beq_nat (x y : Word) : (x == y) = (x.toNat == y.toNat) := by
  by_cases h : x = y
  · rw [h]
    simp
  · exact (beq_eq_false_iff_ne.mpr h).trans
      (beq_eq_false_iff_ne.mpr (fun e => h (BitVec.eq_of_toNat_eq e))).symm

private theorem nat_bool (x y : Nat) : (x == y) = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]

private theorem bitWord_eq_false (b : Bool) : (bitWord b == 0) = !b := by cases b <;> rfl
private theorem bitWord_ne_zero (b : Bool) : (bitWord b != 0) = b := by cases b <;> rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem round_at_quantum (s : ScalarState) (d : Nat) (p : Int)
    (count : (s.read (r 30)).toNat = d) (dBound : d ≤ 2148)
    (clear : s.read (r 17) = 0)
    (fit : (s.read (r 28) ++ s.read (r 5)).toNat < 2^106)
    (nonzero : (s.read (r 28) ++ s.read (r 5)).toNat ≠ 0)
    (retainedBound : (s.read (r 28) ++ s.read (r 5)).toNat / 2^d < 2^53)
    (distance : max (-1074) (p + ((s.read (r 28) ++ s.read (r 5)).toNat.log2 : Int) - 52) - p = (d : Int))
    (biased : (s.read (r 14)).toNat =
      (max (-1074) (p + ((s.read (r 28) ++ s.read (r 5)).toNat.log2 : Int) - 52) + 1075).toNat) :
    let c := (s.read (r 28) ++ s.read (r 5)).toNat
    let rounded := round c (d : Int)
    ∃ fuel path t, runUntil sites 386 fuel 222 s = some (path, t) ∧ 546 ∉ path ∧
      (t.read (r 5)).toNat = rounded.1 ∧
      t.read (r 17) = priorFlags rounded.1 rounded.2 (normalTiny c p) ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let c := (s.read (r 28) ++ s.read (r 5)).toNat
  let q := max (-1074) (p + (c.log2 : Int) - 52)
  let rounded := round c (d : Int)
  have qLo : -1074 ≤ q := Int.le_max_left ..
  have zeroBiased : ((s.read (r 14)) == 1) = decide (q = -1074) := by
    rw [word_beq_nat, biased]
    have same : (q+1075).toNat = 1 ↔ q = -1074 := by omega
    change ((q + 1075).toNat == 1) = _
    simp only [nat_bool, same]
  by_cases dz : d = 0
  · obtain ⟨fuel, path, t, run, safe, value, flags, arg, sign, exp⟩ :=
      discard_extreme s d count dBound (Or.inl dz)
    have norm : rounded = (c, false) := by
      change round c (d : Int) = _
      rw [dz]
      exact round_zero_distance _
    have lo : c = (s.read (r 5)).toNat := by
      have tight : c < 2^53 := by simpa only [dz, Nat.pow_zero, Nat.div_one] using retainedBound
      change (s.read (r 28) ++ s.read (r 5)).toNat = _
      rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (s.read (r 5)).isLt, Nat.shiftLeft_eq]
      have const : (s.read (r 28)).toNat * 2^64 + (s.read (r 5)).toNat < 2^53 := by
        change (s.read (r 28) ++ s.read (r 5)).toNat < 2^53 at tight
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (s.read (r 5)).isLt, Nat.shiftLeft_eq] at tight
        exact tight
      omega
    refine ⟨fuel, path, t, run, safe, ?_, ?_, arg, sign, exp⟩
    · rw [if_pos dz] at value
      change (t.read (r 5)).toNat = rounded.1
      rw [norm, lo, value]
    · rw [if_pos dz, clear] at flags
      change t.read (r 17) = priorFlags rounded.1 rounded.2 (normalTiny c p)
      rw [norm, flags]
      simp only [priorFlags, Bool.false_and, Bool.false_eq_true, and_false, if_false]
      rfl
  by_cases dBig : 128 ≤ d
  · obtain ⟨fuel, path, t, run, safe, value, flags, arg, sign, exp⟩ :=
      discard_extreme s d count dBound (Or.inr dBig)
    have norm : rounded = (0, true) := round_far c d dBig fit nonzero
    refine ⟨fuel, path, t, run, safe, ?_, ?_, arg, sign, exp⟩
    · change (t.read (r 5)).toNat = rounded.1
      rw [if_neg dz] at value
      rw [value, norm]
      rfl
    · change t.read (r 17) = priorFlags rounded.1 rounded.2 (normalTiny c p)
      rw [if_neg dz] at flags
      rw [flags, norm]
      have no : ¬ 2^52 ≤ (0 : Nat) := by decide
      simp only [priorFlags, no, false_and, if_false]
      rfl
  · have retention : c / 2^d + 1 < 2^64 := by
      have near : c / 2^d < 2^53 := retainedBound
      omega
    let shifted := exactShift (s.read (r 28)) (s.read (r 5)) d
    obtain ⟨_, roundPath, post, actual, safeRound, noPack, value, flags, inc, adj, arg, sign, exp⟩ :=
      discard_round s d (by omega) (by omega) count retention
    obtain ⟨carryPath, t, pending, safeCarry, finalFlags, finalValue, finalArg, finalSign, finalExp⟩ :=
      carry_flags_linked post
    have condition : addUnderflow post = (decide (2^52 ≤ rounded.1) && (rounded.2 && normalTiny c p)) := by
      unfold addUnderflow
      rw [exp, zeroBiased, inc, bitWord_ne_zero, adj, bitWord_eq_false,
        word_beq_nat (post.read (r 5)), value]
      change (decide (q = -1074) && _ && !shifted.next && ((round c (d : Int)).1 == 2^52)) = _
      rw [nat_bool]
      exact carry_underflow_reference _ _ d p (by omega) (by omega) retention distance
    have refinedFlags : t.read (r 17) = priorFlags rounded.1 rounded.2 (normalTiny c p) := by
      change post.read (r 17) = bitWord rounded.2 at flags
      rw [finalFlags, flags, condition, priorFlags]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨roundPath.length + 9, roundPath ++ carryPath, t, ?_, ?_, ?_, refinedFlags,
      finalArg.trans arg, finalSign.trans sign, finalExp.trans exp⟩
    · rw [runUntil_continue actual noPack 9, pending]
      rfl
    · exact fun h => (List.mem_append.mp h).elim safeRound safeCarry
    · exact (congrArg BitVec.toNat finalValue).trans value

private theorem unsigned_word {i : Int} (lo : 0 ≤ i) (hi : i < 2^64) :
    (BitVec.ofInt 64 i).toNat = i.toNat := by
  have cast : i = (i.toNat : Int) := (Int.toNat_of_nonneg lo).symm
  conv => lhs; rw [cast]
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem nonzero_finite_reference (a b : Word) (s : ScalarState)
    (expA : (s.read (r 14)).toNat = max 1 (exponent a)) (expB : (s.read (r 15)).toNat = max 1 (exponent b))
    (sigA : (s.read (r 5)).toNat = significand a) (sigB : (s.read (r 6)).toNat = significand b)
    (clear : s.read (r 17) = 0) (sgn : s.read (r 13) = signWord (sign a != sign b))
    (finiteA : exponent a ≠ 2047) (finiteB : exponent b ≠ 2047)
    (za : significand a ≠ 0) (zb : significand b ≠ 0) :
    ∃ fuel path t, runUntil sites 546 fuel 90 s = some (path, t) ∧
      t.read (r 5) = (canonical a b (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical a b (s.read (r 12))).2 := by
  let coeff := significand a * significand b
  let p := power a + power b
  let top := p + (coeff.log2 : Int)
  let q := max (-1074) (top - 52)
  let n := sign a != sign b
  let d := (q-p).toNat
  let biased := (q+1075).toNat
  let rounded := round coeff (d : Int)
  have coeffPos : coeff ≠ 0 := Nat.mul_ne_zero za zb
  have coeffFit : coeff < 2^106 := coefficient_fits _ _
  have logSmall : coeff.log2 ≤ 105 := by
    have below := (Nat.log2_lt coeffPos).mpr coeffFit
    omega
  obtain ⟨pLo, pHi⟩ := inputPower_bounds a b finiteA finiteB
  have pHi' : p ≤ 1944 := by dsimp only [p]; omega
  have distanceNonnegative : 0 ≤ q - p := quantum_shift_nonnegative a b za zb
  have dCast : q - p = (d : Int) := (Int.toNat_of_nonneg distanceNonnegative).symm
  obtain ⟨dBound, biasedLo, biasedHi, retainedBound, roundedBound, subnormal, _⟩ :=
    quantum_bounds coeff d p coeffPos coeffFit pLo pHi' dCast
  obtain ⟨prodPath, product, productRun, productSafe, productValue, productPower, productSign, productArg, productClear⟩ :=
    coefficient_linked s a b expA expB sigA sigB
  have halvesPos : product.read (r 28) ≠ 0 ∨ product.read (r 5) ≠ 0 := by
    by_cases hi : product.read (r 28) = 0#64
    · right
      intro lo
      rw [hi, lo] at productValue
      exact coeffPos productValue.symm
    · exact Or.inl hi
  obtain ⟨pickPath, picked, pickedRun, pickedSafe, pickedSame, hasHalf, startSmall, pickValue⟩ :=
    scan_select_highest product halvesPos
  obtain ⟨_, scanPath, scanned, scanRun, scanSafe, scannedSame, _, logValue⟩ :=
    scan_linked picked hasHalf startSmall
  have topBits : scanned.read (r 30) = BitVec.ofNat 64 coeff.log2 := by
    apply BitVec.eq_of_toNat_eq
    rw [logValue, pickValue, productValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have folded (i : BitVec 5) (ha : i ≠ 29#5) (hb : i ≠ 30#5) (hc : i ≠ 31#5) :
      scanned.read (r i) = product.read (r i) :=
    (scannedSame i ha hb hc).trans (pickedSame i ha hb)
  have powerWord : scanned.read (r 7) = BitVec.ofInt 64 p :=
    (folded 7 (by decide) (by decide) (by decide)).trans productPower
  obtain ⟨qPath, scaled, qRun, qSafe, qBiased, qDistance, _, qThreshold, qSign, qClear, qHigh, qLow⟩ :=
    quantum_linked scanned p coeff.log2 pLo pHi' logSmall powerWord topBits
  have scaledDistance : (scaled.read (r 30)).toNat = d := by
    rw [qDistance]
    change (BitVec.ofInt 64 (q-p)).toNat = d
    exact unsigned_word distanceNonnegative (by omega)
  have bLo : 1 ≤ q+1075 := biasedLo
  have bHi : q+1075 ≤ 4096 := biasedHi
  have scaledBiased : (scaled.read (r 14)).toNat = biased := by
    rw [qBiased]
    exact unsigned_word (by change 0 ≤ q+1075; omega) (by change q+1075 < 2^64; omega)
  have scaledValue : (scaled.read (r 28) ++ scaled.read (r 5)).toNat = coeff := by
    rw [qHigh, qLow, folded 28 (by decide) (by decide) (by decide),
      folded 5 (by decide) (by decide) (by decide), BitVec.toNat_append,
      ← Nat.shiftLeft_add_eq_or_of_lt (product.read (r 5)).isLt, Nat.shiftLeft_eq]
    exact productValue
  have scaledClear : scaled.read (r 17) = 0 :=
    (qClear.trans (folded 17 (by decide) (by decide) (by decide))).trans (productClear.trans clear)
  have scaledSign : scaled.read (r 13) = signWord n :=
    (qSign.trans (folded 13 (by decide) (by decide) (by decide))).trans (productSign.trans sgn)
  have scaledThreshold : scaled.read (r 12) = s.read (r 12) :=
    (qThreshold.trans (folded 12 (by decide) (by decide) (by decide))).trans productArg
  have scaledCount : max (-1074) (p + ((scaled.read (r 28) ++ scaled.read (r 5)).toNat.log2 : Int) - 52) - p =
      (d : Int) := by rw [scaledValue]; exact dCast
  have scaledField : (scaled.read (r 14)).toNat =
      (max (-1074) (p + ((scaled.read (r 28) ++ scaled.read (r 5)).toNat.log2 : Int) - 52) + 1075).toNat := by
    rw [scaledValue]
    exact scaledBiased
  obtain ⟨_, roundingPath, roundingState, roundingRun, roundingSafe, roundValue, roundFlags,
    roundThreshold, roundSign, roundBiased⟩ :=
    round_at_quantum scaled d p scaledDistance dBound scaledClear (scaledValue.symm ▸ coeffFit)
      (scaledValue.symm ▸ coeffPos) (scaledValue.symm ▸ retainedBound) scaledCount scaledField
  rw [scaledValue] at roundValue roundFlags
  have bvBiased : (roundingState.read (r 14)).toNat = biased :=
    (congrArg BitVec.toNat roundBiased).trans scaledBiased
  have smallBias : biased ≤ 4096 := by change (q+1075).toNat ≤ 4096; omega
  obtain ⟨_, packPath, packed, packRun, packSafe, packValue, packFlags, packThreshold⟩ :=
    packed_linked roundingState n biased rounded.1 roundValue roundedBound bvBiased smallBias
      (roundSign.trans scaledSign)
  have nonNaN : isNaN (packed.read (r 5)) = false := packValue ▸ packed_non_nan _ _ _
  have canonicalProductEq : canonicalProduct a b = roundProduct n coeff p := canonical_finite a b finiteA finiteB
  have resultProduct : packed.read (r 5) = (canonicalProduct a b).1 :=
    packValue.trans ((packed_reference_value n coeff d p coeffPos roundedBound dCast subnormal).trans
      (congrArg Prod.fst canonicalProductEq).symm)
  have resultFlags : (packed.read (r 17)).setWidth 5 = raisedFlags (canonicalProduct a b).2 := by
    rw [packFlags, roundFlags, canonicalProductEq]
    exact packed_reference_flags n coeff d p coeffPos dCast subnormal
  have resultArg : packed.read (r 12) = s.read (r 12) :=
    packThreshold.trans (roundThreshold.trans scaledThreshold)
  have cutoffRun := cutoff_linked packed nonNaN
  cases last : runUntil sites 546 12 504 packed with
  | none => simp [last] at cutoffRun
  | some final =>
    obtain ⟨cutPath, t⟩ := final
    rw [last] at cutoffRun
    have actual : (t.read (r 5), (t.read (r 17)).setWidth 5) =
        cutoff (packed.read (r 5)) (packed.read (r 12)) ((packed.read (r 17)).setWidth 5) :=
      Option.some.inj cutoffRun
    rw [resultProduct, resultFlags, resultArg, cutoff_exact] at actual
    refine ⟨prodPath.length + (pickPath.length + (scanPath.length + (qPath.length +
      (roundingPath.length + (packPath.length + 12))))),
      prodPath ++ pickPath ++ scanPath ++ qPath ++ roundingPath ++ packPath ++ cutPath,
      t, ?_, congrArg Prod.fst actual, congrArg Prod.snd actual⟩
    rw [runUntil_continue productRun productSafe, runUntil_continue pickedRun pickedSafe,
      runUntil_continue scanRun scanSafe, runUntil_continue qRun qSafe,
      runUntil_continue roundingRun roundingSafe, runUntil_continue packRun packSafe, last]
    simp only [Option.map_some, List.append_assoc]

theorem nonzero_from_loaded_words (s : ScalarState)
    (finiteA : exponent (s.read (r 5)) ≠ 2047) (finiteB : exponent (s.read (r 6)) ≠ 2047)
    (za : significand (s.read (r 5)) ≠ 0) (zb : significand (s.read (r 6)) ≠ 0) :
    ∃ fuel path t, runUntil sites 546 fuel 10 s = some (path, t) ∧
      t.read (r 5) = (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).2 := by
  obtain ⟨prefixPath, decoded, fields, safePrefix, signField, ea, eb, fa, fb, threshold, full, clear⟩ := fields_linked s
  obtain ⟨_, normPath, norm, linkedNorm, safeNorm, expA, expB, sigA, sigB, keepsSign, keepsThreshold, keepsFlags⟩ :=
    finite_normalize_linked decoded (s.read (r 5)) (s.read (r 6)) ea eb fa fb full finiteA finiteB
  have negative : norm.read (r 13) = signWord (sign (s.read (r 5)) != sign (s.read (r 6))) := by
    rw [keepsSign, signField]
    cases (sign (s.read (r 5)) != sign (s.read (r 6))) <;> rfl
  have left : (norm.read (r 5) == 0) = false := beq_eq_false_iff_ne.mpr
    (fun h => za (sigA.symm.trans (congrArg BitVec.toNat h)))
  have right : (norm.read (r 6) == 0) = false := beq_eq_false_iff_ne.mpr
    (fun h => zb (sigB.symm.trans (congrArg BitVec.toNat h)))
  obtain ⟨selectPath, selectRun, safeSelect⟩ := finite_select norm
  simp only [left, right, Bool.false_or, Bool.false_eq_true, if_false] at selectRun
  obtain ⟨remaining, suffixPath, t, run, product, resultFlags⟩ :=
    nonzero_finite_reference _ _ norm expA expB sigA sigB (keepsFlags.trans clear) negative finiteA finiteB za zb
  refine ⟨prefixPath.length + (normPath.length + (selectPath.length + remaining)),
    prefixPath ++ normPath ++ selectPath ++ suffixPath, t, ?_, ?_, ?_⟩
  · rw [runUntil_continue fields safePrefix, runUntil_continue linkedNorm safeNorm,
      runUntil_continue selectRun safeSelect, run]
    simp only [Option.map_some, List.append_assoc]
  · rwa [keepsThreshold, threshold] at product
  · rwa [keepsThreshold, threshold] at resultFlags

theorem numeric_from_loaded_words (s : ScalarState) :
    ∃ fuel path t, runUntil sites 546 fuel 10 s = some (path, t) ∧
      t.read (r 5) = (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).2 := by
  by_cases ha : exponent (s.read (r 5)) = 2047
  · exact special_from_loaded_words s (.inl ha)
  by_cases hb : exponent (s.read (r 6)) = 2047
  · exact special_from_loaded_words s (.inr hb)
  by_cases za : significand (s.read (r 5)) = 0
  · exact zero_from_loaded_words s ha hb (.inl za)
  by_cases zb : significand (s.read (r 6)) = 0
  · exact zero_from_loaded_words s ha hb (.inr zb)
  exact nonzero_from_loaded_words s ha hb za zb

end Libp2p.Decay.RISCV64
