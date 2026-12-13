import Proofs.DecayRISCV64Threshold
import Proofs.DecayRISCV64Fields
import Proofs.DecayRISCV64Segments

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private def signWord (negative : Bool) : Word :=
  if negative then BitVec.ofNat 64 (2^63) else 0


set_option maxRecDepth 4096 in
theorem zero_linked (s : ScalarState) (negative : Bool) (signField : s.read (r 13) = signWord negative) :
    ∃ t, runUntil sites 504 3 446 s = some ([446, 448, 452], t) ∧
      t.read (r 5) = encode negative 0 0 ∧ t.read (r 17) = s.read (r 17) ∧ t.read (r 12) = s.read (r 12) := by
  let t1 := s.write (r 5) (0)
  have found446 : sites.find? (fun x => x.offset == 446) = some sites9[11] := rfl
  have step446 : scalarStep sites9[11] s = some (.offset 448, t1) := rfl
  let t2 := t1.write (r 5) (registerResult .OR (t1.read (r 5)) (t1.read (r 13)))
  have found448 : sites.find? (fun x => x.offset == 448) = some sites9[12] := rfl
  have step448 : scalarStep sites9[12] t1 = some (.offset 452, t2) := rfl
  have found452 : sites.find? (fun x => x.offset == 452) = some sites9[13] := rfl
  have step452 : scalarStep sites9[13] t2 = some (.offset 504, t2) := rfl
  refine ⟨t2, ?_, ?_, rfl, rfl⟩
  · rw [runUntil_step (by decide) found446 step446,
      runUntil_step (by decide) found448 step448,
      runUntil_step (by decide) found452 step452, runUntil_done]
    rfl
  · change BitVec.ofNat 64 (0 * 2^52) ||| s.read (r 13) = _
    rw [signField]
    cases negative <;> simp only [signWord, encode, if_true, Bool.false_eq_true, if_false] <;> bv_decide

set_option maxRecDepth 4096 in
theorem infinity_linked (s : ScalarState) (negative : Bool) (signField : s.read (r 13) = signWord negative) :
    ∃ t, runUntil sites 504 5 438 s = some ([438, 442, 444, 448, 452], t) ∧
      t.read (r 5) = encode negative 2047 0 ∧ t.read (r 17) = s.read (r 17) ∧ t.read (r 12) = s.read (r 12) := by
  let t1 := s.write (r 5) (2047)
  have found438 : sites.find? (fun x => x.offset == 438) = some sites9[8] := rfl
  have step438 : scalarStep sites9[8] s = some (.offset 442, t1) := rfl
  let t2 := t1.write (r 5) (shiftResult .SLLI (t1.read (r 5)) 52)
  have found442 : sites.find? (fun x => x.offset == 442) = some sites9[9] := rfl
  have step442 : scalarStep sites9[9] t1 = some (.offset 444, t2) := rfl
  have found444 : sites.find? (fun x => x.offset == 444) = some sites9[10] := rfl
  have step444 : scalarStep sites9[10] t2 = some (.offset 448, t2) := rfl
  let t4 := t2.write (r 5) (registerResult .OR (t2.read (r 5)) (t2.read (r 13)))
  have found448 : sites.find? (fun x => x.offset == 448) = some sites9[12] := rfl
  have step448 : scalarStep sites9[12] t2 = some (.offset 452, t4) := rfl
  have found452 : sites.find? (fun x => x.offset == 452) = some sites9[13] := rfl
  have step452 : scalarStep sites9[13] t4 = some (.offset 504, t4) := rfl
  refine ⟨t4, ?_, ?_, rfl, rfl⟩
  · rw [runUntil_step (by decide) found438 step438,
      runUntil_step (by decide) found442 step442,
      runUntil_step (by decide) found444 step444,
      runUntil_step (by decide) found448 step448,
      runUntil_step (by decide) found452 step452, runUntil_done]
    rfl
  · change shiftResult .SLLI 2047 52 ||| s.read (r 13) = _
    have infinity : shiftResult .SLLI 2047 52 = BitVec.ofNat 64 (2047 * 2^52) := by
      change (2047#64 <<< (52 : Nat)) = _
      bv_decide
    rw [infinity]
    rw [signField]
    cases negative <;> simp only [signWord, encode, if_true, Bool.false_eq_true, if_false] <;> bv_decide

set_option maxRecDepth 4096 in
theorem nan_linked (s : ScalarState) :
    ∃ t, runUntil sites 546 4 494 s = some ([494, 498, 500, 502], t) ∧
      t.read (r 5) = canonicalNaN ∧ t.read (r 17) = 16 ∧ t.read (r 12) = s.read (r 12) := by
  let t1 := s.write (r 5) (sign_extend (m := 64) (4095#20 ++ 0#12))
  have found494 : sites.find? (fun x => x.offset == 494) = some sites10[11] := rfl
  have step494 : scalarStep sites10[11] s = some (.offset 498, t1) := rfl
  let t2 := t1.write (r 5) (shiftResult .SLLI (t1.read (r 5)) 39)
  have found498 : sites.find? (fun x => x.offset == 498) = some sites10[12] := rfl
  have step498 : scalarStep sites10[12] t1 = some (.offset 500, t2) := rfl
  let t3 := t2.write (r 17) (16)
  have found500 : sites.find? (fun x => x.offset == 500) = some sites10[13] := rfl
  have step500 : scalarStep sites10[13] t2 = some (.offset 502, t3) := rfl
  have found502 : sites.find? (fun x => x.offset == 502) = some sites11[0] := rfl
  have step502 : scalarStep sites11[0] t3 = some (.offset 546, t3) := rfl
  refine ⟨t3, ?_, ?_, rfl, rfl⟩
  · rw [runUntil_step (by decide) found494 step494,
      runUntil_step (by decide) found498 step498,
      runUntil_step (by decide) found500 step500,
      runUntil_step (by decide) found502 step502, runUntil_done]
    rfl
  · change shiftResult .SLLI (sign_extend (m := 64) (4095#20 ++ 0#12)) 39 = canonicalNaN
    change ((4095#20 ++ 0#12).signExtend 64 <<< (39 : Nat)) = _
    unfold canonicalNaN
    bv_decide

private theorem word_or_zero (a b : Word) : a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  change BitVec.or a b = 0#64 ↔ _
  bv_decide

def specialNaN (s : ScalarState) : Bool :=
  let e1 := s.read (r 14)
  let e2 := s.read (r 15)
  let f1 := s.read (r 5)
  let f2 := s.read (r 6)
  let full := s.read (r 16)
  if e1 == full then f1 != 0 || (if e2 == full then f2 != 0 else (e2 == 0 && f2 == 0))
  else f2 != 0 || (e1 == 0 && f1 == 0)

set_option maxRecDepth 4096 in
theorem special_classify (s : ScalarState) :
    let target := if specialNaN s then 494 else 438
    ∃ path t, runUntil sites target 6 454 s = some (path, t) ∧
      438 ∉ path ∧ 494 ∉ path ∧ 504 ∉ path ∧ 546 ∉ path ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 12) = s.read (r 12) ∧ t.read (r 17) = s.read (r 17) := by
  let e1 := s.read (r 14)
  let e2 := s.read (r 15)
  let f1 := s.read (r 5)
  let f2 := s.read (r 6)
  let full := s.read (r 16)
  let sw1 := s.write (r 5) (f1 ||| e1)
  let sw2 := s.write (r 6) (f2 ||| e2)
  have f454 : sites.find? (fun x => x.offset == 454) = some sites10[0] := rfl
  have f458 : sites.find? (fun x => x.offset == 458) = some sites10[1] := rfl
  have f462 : sites.find? (fun x => x.offset == 462) = some sites10[2] := rfl
  have f466 : sites.find? (fun x => x.offset == 466) = some sites10[3] := rfl
  have f470 : sites.find? (fun x => x.offset == 470) = some sites10[4] := rfl
  have f472 : sites.find? (fun x => x.offset == 472) = some sites10[5] := rfl
  have f476 : sites.find? (fun x => x.offset == 476) = some sites10[6] := rfl
  have f480 : sites.find? (fun x => x.offset == 480) = some sites10[7] := rfl
  have f484 : sites.find? (fun x => x.offset == 484) = some sites10[8] := rfl
  have f488 : sites.find? (fun x => x.offset == 488) = some sites10[9] := rfl
  have f490 : sites.find? (fun x => x.offset == 490) = some sites10[10] := rfl
  have a454 : scalarStep sites10[0] s = some (.offset (if e1 == full then 472 else 458),s) := rfl
  have a458 : scalarStep sites10[1] s = some (.offset (if f2 != 0 then 494 else 462),s) := rfl
  have a462 : scalarStep sites10[2] s = some (.offset 466, sw1) := rfl
  have a466 : scalarStep sites10[3] sw1 = some (.offset (if (f1 ||| e1) != 0 then 438 else 470),sw1) := rfl
  have a470 : scalarStep sites10[4] sw1 = some (.offset 494, sw1) := rfl
  have a472 : scalarStep sites10[5] s = some (.offset (if f1 != 0 then 494 else 476),s) := rfl
  have a476 : scalarStep sites10[6] s = some (.offset (if e2 == full then 490 else 480),s) := rfl
  have a480 : scalarStep sites10[7] s = some (.offset 484, sw2) := rfl
  have a484 : scalarStep sites10[8] sw2 = some (.offset (if (f2 ||| e2) != 0 then 438 else 488),sw2) := rfl
  have a488 : scalarStep sites10[9] sw2 = some (.offset 494, sw2) := rfl
  have a490 : scalarStep sites10[10] s = some (.offset (if f2 == 0 then 438 else 494),s) := rfl
  have zeroOr (x y : Word) : ((x ||| y) != 0) = !(y == 0 && x == 0) := by
    have same : ((x ||| y) == (0 : Word)) = (y == 0 && x == 0) := by
      by_cases xx : x = (0 : Word) <;> by_cases yy : y = (0 : Word)
      · rw [xx, yy]
        rfl
      · have nonzero : (x ||| y) ≠ (0 : Word) := fun eq => yy ((word_or_zero _ _).mp eq).2
        rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr yy, Bool.false_and]
      · have nonzero : (x ||| y) ≠ (0 : Word) := fun eq => xx ((word_or_zero _ _).mp eq).1
        rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr xx, Bool.and_false]
      · have nonzero : (x ||| y) ≠ (0 : Word) := fun eq => xx ((word_or_zero _ _).mp eq).1
        rw [beq_eq_false_iff_ne.mpr nonzero, beq_eq_false_iff_ne.mpr xx, Bool.and_false]
    exact congrArg Bool.not same
  change ∃ path t, runUntil sites (if (if e1 == full then f1 != 0 ||
    (if e2 == full then f2 != 0 else (e2 == 0 && f2 == 0)) else f2 != 0 || (e1 == 0 && f1 == 0))
      then 494 else 438) 6 454 s = some (path, t) ∧ _
  cases exA : e1 == full
  · cases frB : f2 != 0
    · cases zeroA : (e1 == 0 && f1 == 0)
      · simp only [Bool.false_eq_true, Bool.false_or, if_false]
        refine ⟨[454,458,462,466], sw1, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
        rw [runUntil_step (by decide) f454 a454, if_neg (by rw [exA]; decide),
          runUntil_step (by decide) f458 a458, if_neg (by rw [frB]; decide),
          runUntil_step (by decide) f462 a462, runUntil_step (by decide) f466 a466,
          zeroOr, zeroA, Bool.not_false, if_pos (show true = true from rfl), runUntil_done]
        rfl
      · simp only [Bool.false_eq_true, Bool.false_or, if_false, if_true]
        refine ⟨[454,458,462,466,470], sw1, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
        rw [runUntil_step (by decide) f454 a454, if_neg (by rw [exA]; decide),
          runUntil_step (by decide) f458 a458, if_neg (by rw [frB]; decide),
          runUntil_step (by decide) f462 a462, runUntil_step (by decide) f466 a466,
          zeroOr, zeroA, if_neg (by decide), runUntil_step (by decide) f470 a470, runUntil_done]
        rfl
    · simp only [Bool.false_eq_true, Bool.true_or, if_false, if_true]
      refine ⟨[454,458], s, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
      rw [runUntil_step (by decide) f454 a454, if_neg (by rw [exA]; decide),
        runUntil_step (by decide) f458 a458, if_pos frB, runUntil_done]
      rfl
  · cases frA : f1 != 0
    · cases exB : e2 == full
      · cases zeroB : (e2 == 0 && f2 == 0)
        · simp only [Bool.false_eq_true, Bool.false_or, if_true, if_false]
          refine ⟨[454,472,476,480,484], sw2, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
          rw [runUntil_step (by decide) f454 a454, if_pos exA,
            runUntil_step (by decide) f472 a472, if_neg (by rw [frA]; decide),
            runUntil_step (by decide) f476 a476, if_neg (by rw [exB]; decide),
            runUntil_step (by decide) f480 a480, runUntil_step (by decide) f484 a484,
            zeroOr, zeroB, Bool.not_false, if_pos (show true = true from rfl), runUntil_done]
          rfl
        · simp only [Bool.false_eq_true, Bool.false_or, if_true, if_false]
          refine ⟨[454,472,476,480,484,488], sw2, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
          rw [runUntil_step (by decide) f454 a454, if_pos exA,
            runUntil_step (by decide) f472 a472, if_neg (by rw [frA]; decide),
            runUntil_step (by decide) f476 a476, if_neg (by rw [exB]; decide),
            runUntil_step (by decide) f480 a480, runUntil_step (by decide) f484 a484,
            zeroOr, zeroB, if_neg (by decide), runUntil_step (by decide) f488 a488, runUntil_done]
          rfl
      · cases frB : f2 == 0
        · simp only [Bool.false_or, if_true, frB, bne, Bool.not_false]
          refine ⟨[454,472,476,490], s, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
          rw [runUntil_step (by decide) f454 a454, if_pos exA,
            runUntil_step (by decide) f472 a472, if_neg (by rw [frA]; decide),
            runUntil_step (by decide) f476 a476, if_pos exB,
            runUntil_step (by decide) f490 a490, if_neg (by rw [frB]; decide), runUntil_done]
          rfl
        · simp only [Bool.false_or, if_true, frB, bne, Bool.not_true, Bool.false_eq_true, if_false]
          refine ⟨[454,472,476,490], s, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
          rw [runUntil_step (by decide) f454 a454, if_pos exA,
            runUntil_step (by decide) f472 a472, if_neg (by rw [frA]; decide),
            runUntil_step (by decide) f476 a476, if_pos exB,
            runUntil_step (by decide) f490 a490, if_pos frB, runUntil_done]
          rfl
    · simp only [Bool.true_or, if_true]
      refine ⟨[454,472], s, ?_, by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩
      rw [runUntil_step (by decide) f454 a454, if_pos exA,
        runUntil_step (by decide) f472 a472, if_pos frA, runUntil_done]
      rfl

theorem special_entry (s : ScalarState)
    (special : s.read (r 14) = s.read (r 16) ∨ s.read (r 15) = s.read (r 16)) :
    ∃ path, runUntil sites 454 2 48 s = some (path, s) ∧
      438 ∉ path ∧ 494 ∉ path ∧ 504 ∉ path ∧ 546 ∉ path := by
  have f48 : sites.find? (fun x => x.offset == 48) = some sites1[2] := rfl
  have f52 : sites.find? (fun x => x.offset == 52) = some sites1[3] := rfl
  have a48 : scalarStep sites1[2] s =
      some (.offset (if s.read (r 14) == s.read (r 16) then 454 else 52), s) := rfl
  have a52 : scalarStep sites1[3] s =
      some (.offset (if s.read (r 15) == s.read (r 16) then 454 else 56), s) := rfl
  rw [runUntil_step (by decide) f48 a48]
  by_cases first : s.read (r 14) = s.read (r 16)
  · rw [if_pos (beq_iff_eq.mpr first), runUntil_done]
    exact ⟨[48], rfl, by decide, by decide, by decide, by decide⟩
  · rw [if_neg (fun h => first (beq_iff_eq.mp h)), runUntil_step (by decide) f52 a52,
      if_pos (beq_iff_eq.mpr (special.resolve_left first)), runUntil_done]
    exact ⟨[48,52], rfl, by decide, by decide, by decide, by decide⟩

theorem special_recognized (a b : Word) (s : ScalarState)
    (ea : (s.read (r 14)).toNat = exponent a) (eb : (s.read (r 15)).toNat = exponent b)
    (fa : (s.read (r 5)).toNat = fraction a) (fb : (s.read (r 6)).toNat = fraction b)
    (full : s.read (r 16) = 2047) (special : exponent a = 2047 ∨ exponent b = 2047) :
    (canonicalProduct a b).1 =
      if specialNaN s then canonicalNaN else encode (sign a != sign b) 2047 0 := by
  have eqNat (x y : Word) : (x == y) = (x.toNat == y.toNat) := by
    by_cases same : x = y
    · subst y
      simp
    · have differ : x.toNat ≠ y.toNat := fun sameNat => same (BitVec.eq_of_toNat_eq sameNat)
      rw [beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr differ]
  have neZero (x : Word) : (x != 0) = (x.toNat != 0) := congrArg Bool.not (eqNat x 0)
  have zeroDef (x : Word) : isZero x = (exponent x == 0 && fraction x == 0) := by
    rw [isZero, magnitude_components]
    by_cases vanish : fraction x + 2^52 * exponent x = 0
    · have ez : exponent x = 0 := by omega
      have fz : fraction x = 0 := by omega
      simp [ez, fz]
    · have dis : exponent x ≠ 0 ∨ fraction x ≠ 0 := by
        by_cases first : exponent x = 0
        · exact Or.inr (by intro h; apply vanish; simp [first, h])
        · exact Or.inl first
      rcases dis with h | h
      · rw [beq_eq_false_iff_ne.mpr vanish, beq_eq_false_iff_ne.mpr h, Bool.false_and]
      · rw [beq_eq_false_iff_ne.mpr vanish, beq_eq_false_iff_ne.mpr h, Bool.and_false]
  simp only [specialNaN, full, neZero, eqNat, ea, eb, fa, fb,
    show (2047 : Word).toNat = 2047 from rfl, show (0 : Word).toNat = 0 from rfl]
  unfold canonicalProduct
  simp only [isNaN, isInfinity, zeroDef, bne]
  by_cases x : exponent a = 2047 <;> by_cases y : exponent b = 2047
  · simp only [x, y]
    cases (fraction a == 0) <;> cases (fraction b == 0) <;> simp
  · simp only [x, beq_eq_false_iff_ne.mpr y]
    change _ = _
    cases (fraction a == 0) <;> cases (fraction b == 0) <;> cases (exponent b == 0) <;> simp
  · simp only [y, beq_eq_false_iff_ne.mpr x]
    cases (fraction a == 0) <;> cases (fraction b == 0) <;> cases (exponent a == 0) <;> simp
  · exact (special.elim x y).elim

private theorem special_flags (a b : Word) (special : exponent a = 2047 ∨ exponent b = 2047) :
    let product := canonicalProduct a b
    product.2.overflow = false ∧ product.2.underflow = false ∧ product.2.inexact = false ∧
      (product.2.invalid = true → product.1 = canonicalNaN) := by
  unfold canonicalProduct
  split
  · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
  · rename_i notNaN
    split
    · exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
    · have infinite : (isInfinity a || isInfinity b) = true := by
        rcases special with h | h
        · have f : fraction a = 0 := by
            by_cases eq : fraction a = 0
            · exact eq
            · have nan : isNaN a = true := by simp [isNaN, h, eq]
              simp [nan] at notNaN
          simp [isInfinity, h, f]
        · have f : fraction b = 0 := by
            by_cases eq : fraction b = 0
            · exact eq
            · have nan : isNaN b = true := by simp [isNaN, h, eq]
              simp [nan] at notNaN
          simp [isInfinity, h, f]
      rw [if_pos infinite]
      exact ⟨rfl, rfl, rfl, fun h => by contradiction⟩

private theorem infinity_is_number (negative : Bool) :
    isNaN (encode negative 2047 0) = false := by
  cases negative <;> decide +kernel

private theorem nan_is_nan : isNaN canonicalNaN = true := by decide +kernel

theorem special_reference (a b : Word) (s : ScalarState)
    (ea : (s.read (r 14)).toNat = exponent a) (eb : (s.read (r 15)).toNat = exponent b)
    (fa : (s.read (r 5)).toNat = fraction a) (fb : (s.read (r 6)).toNat = fraction b)
    (full : s.read (r 16) = 2047) (clear : s.read (r 17) = 0)
    (sgn : s.read (r 13) = signWord (sign a != sign b))
    (special : exponent a = 2047 ∨ exponent b = 2047) :
    ∃ fuel path t, runUntil sites 546 fuel 48 s = some (path, t) ∧
      t.read (r 5) = (canonical a b (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical a b (s.read (r 12))).2 := by
  have infArg : s.read (r 14) = s.read (r 16) ∨ s.read (r 15) = s.read (r 16) := by
    rcases special with h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq (ea.trans (h.trans (congrArg BitVec.toNat full).symm)))
    · exact Or.inr (BitVec.eq_of_toNat_eq (eb.trans (h.trans (congrArg BitVec.toNat full).symm)))
  obtain ⟨entryPath, entryRun, _, _, _, entrySafe⟩ := special_entry s infArg
  obtain ⟨branches, classified, classifyRun, _, _, _, classifySafe, keepsSign, keepsCutoff, keepsFlags⟩ :=
    special_classify s
  have product := special_recognized a b s ea eb fa fb full special
  obtain ⟨ov, un, ix, invalid⟩ := special_flags a b special
  cases category : specialNaN s
  · rw [category] at product classifyRun
    change (canonicalProduct a b).1 = encode (sign a != sign b) 2047 0 at product
    change runUntil sites 438 6 454 s = some (branches, classified) at classifyRun
    obtain ⟨number, packRun, raw, flags, threshold⟩ :=
      infinity_linked classified _ (keepsSign.trans sgn)
    have nonNaN : isNaN (number.read (r 5)) = false := raw ▸ infinity_is_number _
    have expectedFlags : (canonicalProduct a b).2 = {} := by
      have noInvalid : (canonicalProduct a b).2.invalid = false := by
        cases f : (canonicalProduct a b).2.invalid
        · rfl
        · have nan := invalid f
          have same := (congrArg isNaN product).symm.trans (congrArg isNaN nan)
          rw [nan_is_nan, infinity_is_number] at same
          contradiction
      cases h : (canonicalProduct a b).2 with
      | mk invalid overflow underflow inexact =>
        simp only [h] at noInvalid ov un ix
        simp only [noInvalid, ov, un, ix]
    have cutoffRun := cutoff_linked number nonNaN
    cases cut : runUntil sites 546 12 504 number with
    | none => simp [cut] at cutoffRun
    | some final =>
      obtain ⟨tailPath, t⟩ := final
      rw [cut] at cutoffRun
      have computed : (t.read (r 5), (t.read (r 17)).setWidth 5) =
          cutoff (number.read (r 5)) (number.read (r 12)) ((number.read (r 17)).setWidth 5) :=
        Option.some.inj cutoffRun
      have flagZero : number.read (r 17) = 0 := flags.trans (keepsFlags.trans clear)
      rw [flagZero, raw, threshold, keepsCutoff] at computed
      have raisedZero : (0 : Word).setWidth 5 = raisedFlags {} := rfl
      rw [raisedZero, ← expectedFlags, ← product, cutoff_exact] at computed
      refine ⟨entryPath.length + (branches.length + (([438,442,444,448,452] : List Nat).length + 12)),
        entryPath ++ branches ++ [438,442,444,448,452] ++ tailPath, t, ?_, ?_, ?_⟩
      · rw [runUntil_continue entryRun entrySafe, runUntil_continue classifyRun classifySafe,
          runUntil_continue (stop := 546) packRun (by decide) 12, cut]
        simp only [Option.map_some, List.append_assoc]
      · exact congrArg Prod.fst computed
      · exact congrArg Prod.snd computed
  · rw [category] at product classifyRun
    change (canonicalProduct a b).1 = canonicalNaN at product
    change runUntil sites 494 6 454 s = some (branches, classified) at classifyRun
    obtain ⟨t, packRun, raw, flags, _⟩ := nan_linked classified
    refine ⟨entryPath.length + (branches.length + 4), entryPath ++ branches ++ [494,498,500,502], t, ?_, ?_, ?_⟩
    · rw [runUntil_continue entryRun entrySafe, runUntil_continue classifyRun classifySafe, packRun]
      simp only [Option.map_some, List.append_assoc]
    · have belowNaN : below canonicalNaN (s.read (r 12)) = false := by simp [below, nan_is_nan]
      change _ = update (canonicalProduct a b).1 _
      rw [raw, product]
      unfold update
      rw [if_neg (fun eq => Bool.false_ne_true (belowNaN.symm.trans eq))]
    · have invalidSet : ((canonicalProduct a b).2.invalid || isNaN (canonicalProduct a b).1 ||
          isNaN (s.read (r 12))) = true := by simp [product, nan_is_nan]
      dsimp only [canonical]
      rw [flags, invalidSet]
      simp [raisedFlags, ov, un, ix]

theorem special_from_loaded_words (s : ScalarState)
    (special : exponent (s.read (r 5)) = 2047 ∨ exponent (s.read (r 6)) = 2047) :
    ∃ fuel path t, runUntil sites 546 fuel 10 s = some (path, t) ∧
      t.read (r 5) = (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).1 ∧
      (t.read (r 17)).setWidth 5 = raisedFlags (canonical (s.read (r 5)) (s.read (r 6)) (s.read (r 12))).2 := by
  obtain ⟨prefixPath, decoded, fields, safe, signField, ea, eb, fa, fb, threshold, full, clear⟩ := fields_linked s
  have negative : decoded.read (r 13) = signWord (sign (s.read (r 5)) != sign (s.read (r 6))) := by
    rw [signField]
    cases (sign (s.read (r 5)) != sign (s.read (r 6))) <;> rfl
  obtain ⟨remaining, suffixPath, t, run, product, resultFlags⟩ :=
    special_reference (s.read (r 5)) (s.read (r 6)) decoded ea eb fa fb full clear negative special
  refine ⟨prefixPath.length + remaining, prefixPath ++ suffixPath, t, ?_, ?_, ?_⟩
  · rw [runUntil_continue fields safe remaining, run]
    rfl
  · rwa [threshold] at product
  · rwa [threshold] at resultFlags

end Libp2p.Decay.RISCV64
