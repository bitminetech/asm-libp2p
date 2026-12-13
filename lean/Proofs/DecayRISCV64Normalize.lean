import Proofs.DecayRISCV64Fields
import Proofs.DecayRISCV64Segments

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

@[local simp] private theorem read_after (s : ScalarState) (i j : BitVec 5) (value : Word) :
    (s.write (r i) value).read (r j) =
      if j = 0#5 then 0 else if i = j then value else s.read (r j) := by
  have isZero : ((r j) == zreg) = (j == 0#5) := rfl
  have same : ((r i) == (r j)) = (i == j) := rfl
  simp only [ScalarState.read, ScalarState.write, isZero, same, beq_iff_eq]
  by_cases z : j = 0#5 <;> simp [z]

def normalized (s : ScalarState) (exp sig : BitVec 5) (rawExp : Word) : ScalarState :=
  if rawExp = 0 then s.write (r exp) 1
  else s.write (r sig) (s.read (r sig) ||| (2^52 : Word))

theorem normalize_right (s : ScalarState) (mask : s.read (r 7) = (2^52 : Word))
    (one : s.read (r 16) = 1) :
    runUntil sites 82 3 72 s = some ((if s.read (r 15) = 0 then [72,74,76] else [72,78]),
      normalized s 15 6 (s.read (r 15))) := by
  have found : sites.find? (fun atSite => atSite.offset == 72) = some sites1[10] := rfl
  have step : scalarStep sites1[10] s = some (.offset (if branchTaken .BNE (s.read (r 15)) 0 then 78 else 74), s) := rfl
  rw [runUntil_step (by decide) found step]
  by_cases zero : s.read (r 15) = 0
  · let t := s.write (r 15) (registerResult .ADD 0 (s.read (r 16)))
    have m74 : sites.find? (fun atSite => atSite.offset == 74) = some sites1[11] := rfl
    have m76 : sites.find? (fun atSite => atSite.offset == 76) = some sites1[12] := rfl
    have step74 : scalarStep sites1[11] s = some (.offset 76, t) := rfl
    have step76 : scalarStep sites1[12] t = some (.offset 82, t) := rfl
    have skipped : ¬ branchTaken .BNE (s.read (r 15)) 0 = true := by rw [zero]; decide
    rw [if_neg skipped, if_pos zero]
    rw [runUntil_step (by decide) m74 step74, runUntil_step (by decide) m76 step76,
      runUntil_done]
    unfold normalized
    rw [if_pos zero]
    change some ([72,74,76], s.write (r 15) (0 + s.read (r 16))) = _
    rw [one]
    rfl
  · let t := s.write (r 6) (registerResult .OR (s.read (r 6)) (s.read (r 7)))
    have m78 : sites.find? (fun atSite => atSite.offset == 78) = some sites1[13] := rfl
    have step78 : scalarStep sites1[13] s = some (.offset 82, t) := rfl
    have bit : branchTaken .BNE (s.read (r 15)) 0 = true := by
      exact bne_iff_ne.mpr zero
    rw [if_pos bit, if_neg zero, runUntil_step (by decide) m78 step78, runUntil_done]
    simp only [normalized, if_neg zero, t, registerResult, mask]
    rfl

theorem normalize_left (s : ScalarState) (mask : s.read (r 7) = (2^52 : Word))
    (one : s.read (r 16) = 1) :
    runUntil sites 72 3 62 s = some ((if s.read (r 14) = 0 then [62,64,66] else [62,68]),
      normalized s 14 5 (s.read (r 14))) := by
  have found : sites.find? (fun atSite => atSite.offset == 62) = some sites1[6] := rfl
  have step : scalarStep sites1[6] s = some (.offset (if branchTaken .BNE (s.read (r 14)) 0 then 68 else 64), s) := rfl
  rw [runUntil_step (by decide) found step]
  by_cases zero : s.read (r 14) = 0
  · let t := s.write (r 14) (registerResult .ADD 0 (s.read (r 16)))
    have m74 : sites.find? (fun atSite => atSite.offset == 64) = some sites1[7] := rfl
    have m76 : sites.find? (fun atSite => atSite.offset == 66) = some sites1[8] := rfl
    have step74 : scalarStep sites1[7] s = some (.offset 66, t) := rfl
    have step76 : scalarStep sites1[8] t = some (.offset 72, t) := rfl
    have skipped : ¬ branchTaken .BNE (s.read (r 14)) 0 = true := by rw [zero]; decide
    rw [if_neg skipped, if_pos zero]
    rw [runUntil_step (by decide) m74 step74, runUntil_step (by decide) m76 step76,
      runUntil_done]
    unfold normalized
    rw [if_pos zero]
    change some ([62,64,66], s.write (r 14) (0 + s.read (r 16))) = _
    rw [one]
    rfl
  · let t := s.write (r 5) (registerResult .OR (s.read (r 5)) (s.read (r 7)))
    have m78 : sites.find? (fun atSite => atSite.offset == 68) = some sites1[9] := rfl
    have step78 : scalarStep sites1[9] s = some (.offset 72, t) := rfl
    have bit : branchTaken .BNE (s.read (r 14)) 0 = true := by
      exact bne_iff_ne.mpr zero
    rw [if_pos bit, if_neg zero, runUntil_step (by decide) m78 step78, runUntil_done]
    simp only [normalized, if_neg zero, t, registerResult, mask]
    rfl

private theorem bit52_disjoint (x : Word) (bounded : x.toNat < 2^52) :
    (x ||| (2^52 : Word)).toNat = x.toNat + 2^52 := by
  have maskNat : (2^52 : Word).toNat = 2^52 := by decide +kernel
  rw [BitVec.toNat_or, maskNat, Nat.or_comm]
  simpa only [Nat.one_mul, Nat.add_comm] using (Nat.two_pow_add_eq_or_of_lt bounded 1).symm

theorem normalized_values (s : ScalarState) (raw : Word) (exp sig : BitVec 5)
    (distinct : exp ≠ sig) (expNonzero : exp ≠ 0#5) (sigNonzero : sig ≠ 0#5)
    (e : (s.read (r exp)).toNat = exponent raw) (f : (s.read (r sig)).toNat = fraction raw) :
    ((normalized s exp sig (s.read (r exp))).read (r exp)).toNat = max 1 (exponent raw) ∧
      ((normalized s exp sig (s.read (r exp))).read (r sig)).toNat = significand raw := by
  by_cases expZero : s.read (r exp) = 0
  · have value : exponent raw = 0 := e.symm.trans (congrArg BitVec.toNat expZero)
    rw [normalized, if_pos expZero]
    simp only [read_after, expNonzero, sigNonzero, distinct, if_false, if_true, f, significand, value]
    decide
  · have notZero : exponent raw ≠ 0 := by
      intro bad
      exact expZero (BitVec.eq_of_toNat_eq (e.trans bad))
    rw [normalized, if_neg expZero]
    simp only [read_after, expNonzero, sigNonzero, Ne.symm distinct, if_false, if_true, e, significand,
      if_neg notZero]
    constructor
    · omega
    · have bounded : (s.read (r sig)).toNat < 2^52 := f ▸ Nat.mod_lt _ (by decide)
      rw [bit52_disjoint _ bounded, f, Nat.add_comm]

set_option maxRecDepth 4096 in
theorem coefficient_linked (s : ScalarState) (a b : Word)
    (exA : (s.read (r 14)).toNat = max 1 (exponent a))
    (exB : (s.read (r 15)).toNat = max 1 (exponent b))
    (sigA : (s.read (r 5)).toNat = significand a)
    (sigB : (s.read (r 6)).toNat = significand b) :
    ∃ path t, runUntil sites 110 5 90 s = some (path, t) ∧ 546 ∉ path ∧
      (t.read (r 28)).toNat * 2^64 + (t.read (r 5)).toNat = significand a * significand b ∧
      t.read (r 7) = BitVec.ofInt 64 (power a + power b) ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 12) = s.read (r 12) ∧
      t.read (r 17) = s.read (r 17) := by
  let p1 := s.write (r 7) (registerResult .ADD (s.read (r 14)) (s.read (r 15)))
  let p2 := p1.write (r 7) (immediateResult .ADDI (p1.read (r 7)) 3021)
  let p3 := p2.write (r 7) (immediateResult .ADDI (p2.read (r 7)) 3021)
  let p4 := p3.write (r 28) (BitVec.ofNat 64 ((p3.read (r 5)).toNat * (p3.read (r 6)).toNat / 2^64))
  let t := p4.write (r 5) ((p4.read (r 5)) * (p4.read (r 6)))
  have f90 : sites.find? (fun x => x.offset == 90) = some sites2[2] := rfl
  have f94 : sites.find? (fun x => x.offset == 94) = some sites2[3] := rfl
  have f98 : sites.find? (fun x => x.offset == 98) = some sites2[4] := rfl
  have f102 : sites.find? (fun x => x.offset == 102) = some sites2[5] := rfl
  have f106 : sites.find? (fun x => x.offset == 106) = some sites2[6] := rfl
  have step90 : scalarStep sites2[2] s = some (.offset 94, p1) := rfl
  have step94 : scalarStep sites2[3] p1 = some (.offset 98, p2) := rfl
  have step98 : scalarStep sites2[4] p2 = some (.offset 102, p3) := rfl
  have step102 : scalarStep sites2[5] p3 = some (.offset 106, p4) := rfl
  have step106 : scalarStep sites2[6] p4 = some (.offset 110, t) := rfl
  refine ⟨[90, 94, 98, 102, 106], t, ?_, by decide, ?_, ?_, rfl, rfl, rfl⟩
  · rw [runUntil_step (by decide) f90 step90, runUntil_step (by decide) f94 step94,
      runUntil_step (by decide) f98 step98, runUntil_step (by decide) f102 step102,
      runUntil_step (by decide) f106 step106, runUntil_done]
    rfl
  · change (BitVec.ofNat 64 ((s.read (r 5)).toNat * (s.read (r 6)).toNat / 2^64)).toNat * 2^64 +
      ((s.read (r 5)) * (s.read (r 6))).toNat = _
    simp only [BitVec.toNat_ofNat, BitVec.toNat_mul, sigA, sigB]
    have fit : significand a * significand b / 2^64 < 2^64 := by
      have coef := coefficient_fits a b
      omega
    rw [Nat.mod_eq_of_lt fit]
    exact (Nat.div_add_mod' _ _)
  · change (s.read (r 14) + s.read (r 15) + BitVec.ofInt 64 (-1075) + BitVec.ofInt 64 (-1075)) = _
    have wordA : s.read (r 14) = BitVec.ofInt 64 (Int.ofNat (max 1 (exponent a))) := by
      rw [← exA]
      simp
    have wordB : s.read (r 15) = BitVec.ofInt 64 (Int.ofNat (max 1 (exponent b))) := by
      rw [← exB]
      simp
    rw [wordA, wordB, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    unfold power
    omega

private theorem finite_prepare (s : ScalarState)
    (first : s.read (r 14) ≠ s.read (r 16)) (second : s.read (r 15) ≠ s.read (r 16)) :
    let t := (s.write (r 16) 1).write (r 7) (2^52 : Word)
    runUntil sites 62 4 48 s = some ([48,52,56,58], t) := by
  let mid := s.write (r 16) 1
  let t := mid.write (r 7) (2^52 : Word)
  have f48 : sites.find? (fun x => x.offset == 48) = some sites1[2] := rfl
  have f52 : sites.find? (fun x => x.offset == 52) = some sites1[3] := rfl
  have f56 : sites.find? (fun x => x.offset == 56) = some sites1[4] := rfl
  have f58 : sites.find? (fun x => x.offset == 58) = some sites1[5] := rfl
  have a48 : scalarStep sites1[2] s =
      some (.offset (if s.read (r 14) == s.read (r 16) then 454 else 52), s) := rfl
  have a52 : scalarStep sites1[3] s =
      some (.offset (if s.read (r 15) == s.read (r 16) then 454 else 56), s) := rfl
  have a56 : scalarStep sites1[4] s = some (.offset 58, mid) := rfl
  have a58 : scalarStep sites1[5] mid = some (.offset 62, t) := by
    change some (StepTarget.offset 62, mid.write (r 7) (shiftResult .SLLI 1 52)) = _
    have mask : shiftResult .SLLI 1 52 = (2^52 : Word) := by decide +kernel
    rw [mask]
  dsimp only
  rw [runUntil_step (by decide) f48 a48, if_neg (fun h => first (beq_iff_eq.mp h)),
    runUntil_step (by decide) f52 a52, if_neg (fun h => second (beq_iff_eq.mp h)),
    runUntil_step (by decide) f56 a56, runUntil_step (by decide) f58 a58, runUntil_done]
  rfl

private theorem normalized_other (s : ScalarState) (e f target : BitVec 5) (exp : Word)
    (left : e ≠ target) (right : f ≠ target) :
    (normalized s e f exp).read (r target) = s.read (r target) := by
  unfold normalized
  split <;> by_cases z : target = 0#5
  · rw [read_after, if_pos z, z]
    rfl
  · rw [read_after, if_neg z, if_neg left]
  · rw [read_after, if_pos z, z]
    rfl
  · rw [read_after, if_neg z, if_neg right]

set_option maxRecDepth 4096 in
theorem finite_normalize_linked (s : ScalarState) (a b : Word)
    (ea : (s.read (r 14)).toNat = exponent a) (eb : (s.read (r 15)).toNat = exponent b)
    (fa : (s.read (r 5)).toNat = fraction a) (fb : (s.read (r 6)).toNat = fraction b)
    (full : s.read (r 16) = 2047) (finiteA : exponent a ≠ 2047) (finiteB : exponent b ≠ 2047) :
    ∃ fuel path t, runUntil sites 82 fuel 48 s = some (path, t) ∧ 546 ∉ path ∧
      (t.read (r 14)).toNat = max 1 (exponent a) ∧ (t.read (r 15)).toNat = max 1 (exponent b) ∧
      (t.read (r 5)).toNat = significand a ∧ (t.read (r 6)).toNat = significand b ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 12) = s.read (r 12) ∧ t.read (r 17) = s.read (r 17) := by
  have notFullA : s.read (r 14) ≠ s.read (r 16) := by
    intro eq
    exact finiteA (ea.symm.trans ((congrArg BitVec.toNat (eq.trans full))))
  have notFullB : s.read (r 15) ≠ s.read (r 16) := by
    intro eq
    exact finiteB (eb.symm.trans ((congrArg BitVec.toNat (eq.trans full))))
  let initialized := (s.write (r 16) 1).write (r 7) (2^52 : Word)
  let left := normalized initialized 14 5 (initialized.read (r 14))
  let right := normalized left 15 6 (left.read (r 15))
  let leftPath := if initialized.read (r 14) = 0 then [62,64,66] else [62,68]
  let rightPath := if left.read (r 15) = 0 then [72,74,76] else [72,78]
  have prep := finite_prepare s notFullA notFullB
  have stepLeft : runUntil sites 72 3 62 initialized = some (leftPath, left) := normalize_left initialized rfl rfl
  have checkMask : left.read (r 7) = (2^52 : Word) := normalized_other _ _ _ _ _ (by decide) (by decide)
  have checkOne : left.read (r 16) = 1 := normalized_other _ _ _ _ _ (by decide) (by decide)
  have stepRight : runUntil sites 82 3 72 left = some (rightPath, right) := normalize_right left checkMask checkOne
  have leftExp : left.read (r 15) = s.read (r 15) := normalized_other _ _ _ _ _ (by decide) (by decide)
  have leftSig : left.read (r 6) = s.read (r 6) := normalized_other _ _ _ _ _ (by decide) (by decide)
  obtain ⟨expA, sigA⟩ := normalized_values initialized a 14 5 (by decide) (by decide) (by decide) ea fa
  obtain ⟨expB, sigB⟩ := normalized_values left b 15 6 (by decide) (by decide) (by decide)
    ((congrArg BitVec.toNat leftExp).trans eb) ((congrArg BitVec.toNat leftSig).trans fb)
  refine ⟨([48,52,56,58] : List Nat).length + (leftPath.length + 3),
    [48,52,56,58] ++ leftPath ++ rightPath, right, ?_, ?_, ?_, expB, ?_, sigB, ?_, ?_, ?_⟩
  · have safeLeft : 82 ∉ leftPath := by unfold leftPath; split <;> decide
    have safePrep : 82 ∉ ([48,52,56,58] : List Nat) := by decide
    rw [runUntil_continue prep safePrep, runUntil_continue stepLeft safeLeft, stepRight]
    simp only [Option.map_some, List.append_assoc]
  · unfold leftPath rightPath
    split <;> split <;> decide
  · exact (congrArg BitVec.toNat (normalized_other _ _ _ _ _ (by decide) (by decide))).trans expA
  · exact (congrArg BitVec.toNat (normalized_other _ _ _ _ _ (by decide) (by decide))).trans sigA
  · exact (normalized_other _ _ _ _ _ (by decide) (by decide)).trans
      (normalized_other _ _ _ _ _ (by decide) (by decide))
  · exact (normalized_other _ _ _ _ _ (by decide) (by decide)).trans
      (normalized_other _ _ _ _ _ (by decide) (by decide))
  · exact (normalized_other _ _ _ _ _ (by decide) (by decide)).trans
      (normalized_other _ _ _ _ _ (by decide) (by decide))

end Libp2p.Decay.RISCV64
