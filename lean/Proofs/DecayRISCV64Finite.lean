import Proofs.DecayRISCV64Normalize
import Proofs.DecayRISCV64Special

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

theorem canonical_finite (a b : Word) (fa : exponent a ≠ 2047) (fb : exponent b ≠ 2047) :
    canonicalProduct a b = finiteProduct a b := by
  have ha : (exponent a == 2047) = false := beq_eq_false_iff_ne.mpr fa
  have hb : (exponent b == 2047) = false := beq_eq_false_iff_ne.mpr fb
  simp [canonicalProduct, isNaN, isInfinity, ha, hb]

theorem finite_select (s : ScalarState) :
    let target := if s.read (r 5) == 0 || s.read (r 6) == 0 then 446 else 90
    ∃ path, runUntil sites target 2 82 s = some (path, s) ∧ 546 ∉ path := by
  have f82 : sites.find? (fun x => x.offset == 82) = some sites2[0] := rfl
  have f86 : sites.find? (fun x => x.offset == 86) = some sites2[1] := rfl
  have a82 : scalarStep sites2[0] s =
      some (.offset (if s.read (r 5) == 0 then 446 else 86), s) := rfl
  have a86 : scalarStep sites2[1] s =
      some (.offset (if s.read (r 6) == 0 then 446 else 90), s) := rfl
  dsimp only
  cases left : s.read (r 5) == 0
  · cases right : s.read (r 6) == 0
    · simp only [Bool.false_or, Bool.false_eq_true, if_false]
      refine ⟨[82,86], ?_, by decide⟩
      rw [runUntil_step (by decide) f82 a82, if_neg (by rw [left]; decide),
        runUntil_step (by decide) f86 a86, if_neg (by rw [right]; decide), runUntil_done]
      rfl
    · simp only [Bool.false_or, if_true]
      refine ⟨[82,86], ?_, by decide⟩
      rw [runUntil_step (by decide) f82 a82, if_neg (by rw [left]; decide),
        runUntil_step (by decide) f86 a86, if_pos right, runUntil_done]
      rfl
  · simp only [Bool.true_or, if_true]
    refine ⟨[82], ?_, by decide⟩
    rw [runUntil_step (by decide) f82 a82, if_pos left, runUntil_done]
    rfl

private theorem zero_nonNaN (negative : Bool) : isNaN (encode negative 0 0) = false := by
  cases negative <;> decide +kernel

set_option maxRecDepth 4096 in
theorem zero_finite_reference (a b : Word) (s : ScalarState)
    (sigA : (s.read (r 5)).toNat = significand a) (sigB : (s.read (r 6)).toNat = significand b)
    (clear : s.read (r 17) = 0) (sgn : s.read (r 13) = signWord (sign a != sign b))
    (finiteA : exponent a ≠ 2047) (finiteB : exponent b ≠ 2047)
    (zero : significand a = 0 ∨ significand b = 0) :
    ∃ fuel path t, runUntil sites 546 fuel 82 s = some (path, t) ∧
      t.read (r 5) = (canonical a b (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical a b (s.read (r 12))).2 := by
  have value : canonicalProduct a b = (encode (sign a != sign b) 0 0, {}) := by
    rw [canonical_finite a b finiteA finiteB]
    rcases zero with h | h <;> simp [finiteProduct, roundProduct, h]
  have test : (s.read (r 5) == 0 || s.read (r 6) == 0) = true := by
    rcases zero with h | h
    · have vanish : s.read (r 5) = 0 := BitVec.eq_of_toNat_eq (sigA.trans h)
      rw [beq_iff_eq.mpr vanish, Bool.true_or]
    · have vanish : s.read (r 6) = 0 := BitVec.eq_of_toNat_eq (sigB.trans h)
      rw [beq_iff_eq.mpr vanish, Bool.or_true]
  obtain ⟨selectPath, selectRun, safe⟩ := finite_select s
  simp only [test, if_true] at selectRun
  obtain ⟨number, packRun, raw, flags, threshold⟩ := zero_linked s _ sgn
  have nonNaN : isNaN (number.read (r 5)) = false := raw ▸ zero_nonNaN _
  have cutoffRun := cutoff_linked number nonNaN
  cases cut : runUntil sites 546 12 504 number with
  | none => simp [cut] at cutoffRun
  | some final =>
    obtain ⟨tailPath, t⟩ := final
    rw [cut] at cutoffRun
    have pair : (t.read (r 5), (t.read (r 17)).setWidth 5) =
        cutoff (number.read (r 5)) (number.read (r 12)) ((number.read (r 17)).setWidth 5) :=
      Option.some.inj cutoffRun
    rw [flags, clear, raw, threshold] at pair
    have raisedZero : (0 : Word).setWidth 5 = raisedFlags {} := rfl
    rw [raisedZero, cutoff_exact] at pair
    have computed : (t.read (r 5), (t.read (r 17)).setWidth 5) =
        ((canonical a b (s.read (r 12))).1, raisedFlags (canonical a b (s.read (r 12))).2) := by
      unfold canonical
      rw [value]
      exact pair
    refine ⟨selectPath.length + (([446,448,452] : List Nat).length + 12),
      selectPath ++ [446,448,452] ++ tailPath, t, ?_, congrArg Prod.fst computed, congrArg Prod.snd computed⟩
    rw [runUntil_continue selectRun safe, runUntil_continue (stop := 546) packRun (by decide) 12, cut]
    simp only [Option.map_some, List.append_assoc]

theorem zero_from_loaded_words (s : ScalarState)
    (finiteA : exponent (s.read (r 5)) ≠ 2047) (finiteB : exponent (s.read (r 6)) ≠ 2047)
    (zero : significand (s.read (r 5)) = 0 ∨ significand (s.read (r 6)) = 0) :
    ∃ fuel path t, runUntil sites 546 fuel 10 s = some (path, t) ∧
      t.read (r 5) = (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).2 := by
  obtain ⟨prefixPath, decoded, fields, safePrefix, signField, ea, eb, fa, fb, threshold, full, clear⟩ := fields_linked s
  obtain ⟨_, normPath, norm, linkedNorm, safeNorm, _, _, sigA, sigB, keepsSign, keepsThreshold, keepsFlags⟩ :=
    finite_normalize_linked decoded (s.read (r 5)) (s.read (r 6)) ea eb fa fb full finiteA finiteB
  have negative : norm.read (r 13) = signWord (sign (s.read (r 5)) != sign (s.read (r 6))) := by
    rw [keepsSign, signField]
    cases (sign (s.read (r 5)) != sign (s.read (r 6))) <;> rfl
  obtain ⟨remaining, suffixPath, t, run, product, resultFlags⟩ :=
    zero_finite_reference _ _ norm sigA sigB (keepsFlags.trans clear) negative finiteA finiteB zero
  refine ⟨prefixPath.length + (normPath.length + remaining), prefixPath ++ normPath ++ suffixPath, t, ?_, ?_, ?_⟩
  · rw [runUntil_continue fields safePrefix, runUntil_continue linkedNorm safeNorm, run]
    simp only [Option.map_some, List.append_assoc]
  · rwa [keepsThreshold, threshold] at product
  · rwa [keepsThreshold, threshold] at resultFlags

end Libp2p.Decay.RISCV64
