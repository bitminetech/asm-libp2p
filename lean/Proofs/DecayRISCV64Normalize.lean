import Proofs.DecayRISCV64Fields

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem ignorePath (offset : Nat) (tail : Option (List Nat × ScalarState)) :
    (tail.map fun after => (offset :: after.1, after.2)).map Prod.snd = tail.map Prod.snd := by
  cases tail <;> rfl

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
    (runUntil sites 82 3 72 s).map Prod.snd = some (normalized s 15 6 (s.read (r 15))) := by
  have found : sites.find? (fun atSite => atSite.offset == 72) = some sites1[10] := rfl
  have step : scalarStep sites1[10] s = some (.offset (if branchTaken .BNE (s.read (r 15)) 0 then 78 else 74), s) := rfl
  rw [runUntil_step (by decide) found step, ignorePath]
  by_cases zero : s.read (r 15) = 0
  · let t := s.write (r 15) (registerResult .ADD 0 (s.read (r 16)))
    have m74 : sites.find? (fun atSite => atSite.offset == 74) = some sites1[11] := rfl
    have m76 : sites.find? (fun atSite => atSite.offset == 76) = some sites1[12] := rfl
    have step74 : scalarStep sites1[11] s = some (.offset 76, t) := rfl
    have step76 : scalarStep sites1[12] t = some (.offset 82, t) := rfl
    have skipped : ¬ branchTaken .BNE (s.read (r 15)) 0 = true := by rw [zero]; decide
    rw [if_neg skipped]
    rw [runUntil_step (by decide) m74 step74, ignorePath, runUntil_step (by decide) m76 step76,
      ignorePath, runUntil_done]
    unfold normalized
    rw [if_pos zero]
    change some (s.write (r 15) (0 + s.read (r 16))) = _
    rw [one]
    rfl
  · let t := s.write (r 6) (registerResult .OR (s.read (r 6)) (s.read (r 7)))
    have m78 : sites.find? (fun atSite => atSite.offset == 78) = some sites1[13] := rfl
    have step78 : scalarStep sites1[13] s = some (.offset 82, t) := rfl
    have bit : branchTaken .BNE (s.read (r 15)) 0 = true := by
      exact bne_iff_ne.mpr zero
    rw [if_pos bit, runUntil_step (by decide) m78 step78, ignorePath, runUntil_done]
    simp only [Option.map_some, normalized, if_neg zero, t, registerResult, mask]

theorem normalize_left (s : ScalarState) (mask : s.read (r 7) = (2^52 : Word))
    (one : s.read (r 16) = 1) :
    (runUntil sites 72 3 62 s).map Prod.snd = some (normalized s 14 5 (s.read (r 14))) := by
  have found : sites.find? (fun atSite => atSite.offset == 62) = some sites1[6] := rfl
  have step : scalarStep sites1[6] s = some (.offset (if branchTaken .BNE (s.read (r 14)) 0 then 68 else 64), s) := rfl
  rw [runUntil_step (by decide) found step, ignorePath]
  by_cases zero : s.read (r 14) = 0
  · let t := s.write (r 14) (registerResult .ADD 0 (s.read (r 16)))
    have m74 : sites.find? (fun atSite => atSite.offset == 64) = some sites1[7] := rfl
    have m76 : sites.find? (fun atSite => atSite.offset == 66) = some sites1[8] := rfl
    have step74 : scalarStep sites1[7] s = some (.offset 66, t) := rfl
    have step76 : scalarStep sites1[8] t = some (.offset 72, t) := rfl
    have skipped : ¬ branchTaken .BNE (s.read (r 14)) 0 = true := by rw [zero]; decide
    rw [if_neg skipped]
    rw [runUntil_step (by decide) m74 step74, ignorePath, runUntil_step (by decide) m76 step76,
      ignorePath, runUntil_done]
    unfold normalized
    rw [if_pos zero]
    change some (s.write (r 14) (0 + s.read (r 16))) = _
    rw [one]
    rfl
  · let t := s.write (r 5) (registerResult .OR (s.read (r 5)) (s.read (r 7)))
    have m78 : sites.find? (fun atSite => atSite.offset == 68) = some sites1[9] := rfl
    have step78 : scalarStep sites1[9] s = some (.offset 72, t) := rfl
    have bit : branchTaken .BNE (s.read (r 14)) 0 = true := by
      exact bne_iff_ne.mpr zero
    rw [if_pos bit, runUntil_step (by decide) m78 step78, ignorePath, runUntil_done]
    simp only [Option.map_some, normalized, if_neg zero, t, registerResult, mask]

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
    ∃ path t, runUntil sites 110 5 90 s = some (path, t) ∧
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
  refine ⟨[90, 94, 98, 102, 106], t, ?_, ?_, ?_, rfl, rfl, rfl⟩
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

end Libp2p.Decay.RISCV64
