import Models.BehaviourPenaltyRISCV64Scalar
import Proofs.BehaviourPenaltyRISCV64Finish

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def nonzeroBit (w : Word) : Word :=
  zero_extend (m := 64) (bool_to_bit (zopz0zI_u 0 w))

theorem nonzeroBit_spec (w : Word) : nonzeroBit w = if w.toNat = 0 then 0#64 else 1#64 := by
  have flag : zopz0zI_u 0 w = (w.toNat != 0) := by
    apply Bool.eq_iff_iff.mpr
    change decide (0 < Int.ofNat w.toNat) = true ↔ _
    rw [decide_eq_true_eq]
    exact Int.natCast_pos.trans (Nat.pos_iff_ne_zero.trans bne_iff_ne.symm)
  unfold nonzeroBit
  rw [flag]
  by_cases h : w.toNat = 0
  · simp [h, bool_to_bit]
    rfl
  · rw [if_neg h, show (w.toNat != 0) = true from bne_iff_ne.mpr h]
    rfl

def roundGuardWord (padded : Word) : Word :=
  (padded + 3#64 + ((padded >>> (3 : Nat)) &&& 1#64)) >>> (3 : Nat)

def finishWord (s : ScalarState) : Word :=
  (((s.read (.Regidx 15) + (-1#64)) <<< (52 : Nat)) + roundGuardWord (s.read (.Regidx 6)))
    ||| (s.read (.Regidx 28) <<< (63 : Nat))

def finishFlags (s : ScalarState) : Word :=
  s.read (.Regidx 12) ||| nonzeroBit (s.read (.Regidx 6) &&& 7#64)

theorem round_leaf (s : ScalarState) (fuel : Nat) :
    ∃ out, runUntil 332 (fuel+13) 290 s =
      some ([290, 294, 298, 302, 306, 310, 312, 314, 318, 320, 322, 326, 328], out) ∧
      out.read (.Regidx 13) = finishWord s ∧ out.read (.Regidx 12) = finishFlags s := by
  let sig := s.read (.Regidx 6)
  let lost := nonzeroBit (sig &&& 7#64)
  let parity := (sig >>> (3 : Nat)) &&& 1#64
  let rounded := roundGuardWord sig
  let scaled := (s.read (.Regidx 15) + (-1#64)) <<< (52 : Nat)
  let neg := s.read (.Regidx 28) <<< (63 : Nat)
  let s1 := s.write (.Regidx 5) (sig &&& 7#64)
  let at290 := scalarSites[93]'(by decide +kernel)
  have fetch290 : siteAt 290 = some at290 := rfl
  have step290 : scalarStep at290 s = some (.offset 294, s1) := rfl
  let s2 := s1.write (.Regidx 5) lost
  let at294 := scalarSites[94]'(by decide +kernel)
  have fetch294 : siteAt 294 = some at294 := rfl
  have step294 : scalarStep at294 s1 = some (.offset 298, s2) := rfl
  let s3 := s2.write (.Regidx 12) (s.read (.Regidx 12) ||| lost)
  let at298 := scalarSites[95]'(by decide +kernel)
  have fetch298 : siteAt 298 = some at298 := rfl
  have step298 : scalarStep at298 s2 = some (.offset 302, s3) := rfl
  let s4 := s3.write (.Regidx 5) (sig >>> (3 : Nat))
  let at302 := scalarSites[96]'(by decide +kernel)
  have fetch302 : siteAt 302 = some at302 := rfl
  have step302 : scalarStep at302 s3 = some (.offset 306, s4) := rfl
  let s5 := s4.write (.Regidx 5) parity
  let at306 := scalarSites[97]'(by decide +kernel)
  have fetch306 : siteAt 306 = some at306 := rfl
  have step306 : scalarStep at306 s4 = some (.offset 310, s5) := rfl
  let s6 := s5.write (.Regidx 6) (sig + 3)
  let at310 := scalarSites[98]'(by decide +kernel)
  have fetch310 : siteAt 310 = some at310 := rfl
  have step310 : scalarStep at310 s5 = some (.offset 312, s6) := rfl
  let s7 := s6.write (.Regidx 6) (sig + 3 + parity)
  let at312 := scalarSites[99]'(by decide +kernel)
  have fetch312 : siteAt 312 = some at312 := rfl
  have step312 : scalarStep at312 s6 = some (.offset 314, s7) := rfl
  let s8 := s7.write (.Regidx 6) rounded
  let at314 := scalarSites[100]'(by decide +kernel)
  have fetch314 : siteAt 314 = some at314 := rfl
  have step314 : scalarStep at314 s7 = some (.offset 318, s8) := rfl
  let s9 := s8.write (.Regidx 15) (s.read (.Regidx 15) + (-1#64))
  let at318 := scalarSites[101]'(by decide +kernel)
  have fetch318 : siteAt 318 = some at318 := rfl
  have step318 : scalarStep at318 s8 = some (.offset 320, s9) := rfl
  let s10 := s9.write (.Regidx 15) scaled
  let at320 := scalarSites[102]'(by decide +kernel)
  have fetch320 : siteAt 320 = some at320 := rfl
  have step320 : scalarStep at320 s9 = some (.offset 322, s10) := rfl
  let s11 := s10.write (.Regidx 13) (scaled + rounded)
  let at322 := scalarSites[103]'(by decide +kernel)
  have fetch322 : siteAt 322 = some at322 := rfl
  have step322 : scalarStep at322 s10 = some (.offset 326, s11) := rfl
  let s12 := s11.write (.Regidx 28) neg
  let at326 := scalarSites[104]'(by decide +kernel)
  have fetch326 : siteAt 326 = some at326 := rfl
  have step326 : scalarStep at326 s11 = some (.offset 328, s12) := rfl
  let s13 := s12.write (.Regidx 13) ((scaled + rounded) ||| neg)
  let at328 := scalarSites[105]'(by decide +kernel)
  have fetch328 : siteAt 328 = some at328 := rfl
  have step328 : scalarStep at328 s12 = some (.offset 332, s13) := rfl
  refine ⟨s13, ?_, rfl, rfl⟩
  rw [
    runUntil_step (by decide) fetch290 step290,
    runUntil_step (by decide) fetch294 step294,
    runUntil_step (by decide) fetch298 step298,
    runUntil_step (by decide) fetch302 step302,
    runUntil_step (by decide) fetch306 step306,
    runUntil_step (by decide) fetch310 step310,
    runUntil_step (by decide) fetch312 step312,
    runUntil_step (by decide) fetch314 step314,
    runUntil_step (by decide) fetch318 step318,
    runUntil_step (by decide) fetch320 step320,
    runUntil_step (by decide) fetch322 step322,
    runUntil_step (by decide) fetch326 step326,
    runUntil_step (by decide) fetch328 step328, runUntil_done]
  rfl

private theorem packWord (mag sgn : Word) (p : Nat) (neg : Bool)
    (unsigned : mag.toNat = p) (signValue : sgn = if neg then 1#64 else 0)
    (payload : p < 2^63) :
    mag ||| (sgn <<< (63 : Nat)) = BitVec.ofNat 64 ((if neg then 2^63 else 0) + p) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, unsigned, signValue]
  cases neg
  · simp only [Bool.false_eq_true, if_false, Nat.zero_add]
    change p ||| 0 = p % 2^64
    rw [Nat.or_zero, Nat.mod_eq_of_lt (Nat.lt_trans payload (by decide : 2^63 < 2^64))]
  · simp only [if_true]
    change p ||| (1#64 <<< (63 : Nat)).toNat = (2^63 + p) % 2^64
    have high : (1#64 <<< (63 : Nat)).toNat = 2^63 := by decide +kernel
    have fit : 2^63 + p < 2^64 := Nat.add_lt_add_left payload _
    rw [high, Nat.or_comm, Nat.mod_eq_of_lt fit]
    exact (Nat.two_pow_add_eq_or_of_lt payload 1).symm

private theorem guardParts (w : Word) (high : w.toNat < 2^56) :
    (roundGuardWord w).toNat = (w.toNat + 3 + (w.toNat/8)%2)/8 := by
  let n := w.toNat
  let sig := (n + 3 + n / 8 % 2) / 8
  change n < 2^56 at high
  have rNat : (roundGuardWord w).toNat = sig := by
    have odd : ((w >>> (3 : Nat)) &&& 1#64).toNat = n / 8 % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.and_one_is_mod _
    rw [roundGuardWord, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_add_of_lt, BitVec.toNat_add_of_lt, odd]
    · rfl
    · change n + 3 < 2^64
      omega
    · rw [BitVec.toNat_add_of_lt, odd]
      · change n + 3 + n / 8 % 2 < 2^64
        omega
      · change n + 3 < 2^64
        omega
  exact rNat

private theorem expPart (ew : Word) (scale : Nat) (exp : ew.toNat = scale+4)
    (fit : (scale+3)*2^52 < 2^64) :
    ((ew + (-1#64)) <<< (52 : Nat)).toNat = (scale+3)*2^52 := by
  have eLower : (1#64) ≤ ew := by
    change 1 ≤ ew.toNat
    rw [exp]
    omega
  have dec : (ew + (-1#64)).toNat = scale+3 := by
    have raw := BitVec.toNat_sub_of_le eLower
    change (ew - 1#64).toNat = ew.toNat - 1 at raw
    rw [BitVec.sub_eq_add_neg] at raw
    have value : ew.toNat = scale+4 := exp
    rw [raw, value]
    omega
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, dec, Nat.mod_eq_of_lt fit]

private theorem flagsPart (s : ScalarState) :
    finishFlags s = s.read (.Regidx 12) |||
      (if (s.read (.Regidx 6)).toNat % 8 != 0 then 1#64 else 0) := by
  let w := s.read (.Regidx 6)
  let n := w.toNat
  have mask : (w &&& 7#64).toNat = w.toNat % 8 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  unfold finishFlags
  rw [nonzeroBit_spec, mask]
  change s.read (.Regidx 12) ||| (if n % 8 = 0 then 0 else 1) =
    s.read (.Regidx 12) ||| (if n % 8 != 0 then 1 else 0)
  by_cases z : n % 8 = 0
  · simp [z]
  · have lost : (n % 8 != 0) = true := bne_iff_ne.mpr z
    simp [z, lost]


theorem finish_reference (s : ScalarState) (negative : Bool) (scale : Nat)
    (signValue : s.read (.Regidx 28) = if negative then 1#64 else 0)
    (exponentValue : (s.read (.Regidx 15)).toNat = scale + 4)
    (low : 2^55 ≤ (s.read (.Regidx 6)).toNat) (high : (s.read (.Regidx 6)).toNat < 2^56)
    (finite : (roundUnits negative ((s.read (.Regidx 6)).toNat * 2^scale)).2.overflow = false) :
    let expected := roundUnits negative ((s.read (.Regidx 6)).toNat * 2^scale)
    finishWord s = expected.1 ∧
      finishFlags s = s.read (.Regidx 12) ||| (if expected.2.inexact then 1#64 else 0) := by
  dsimp only
  let w := s.read (.Regidx 6)
  let n := w.toNat
  let sig := (n + 3 + n / 8 % 2) / 8
  change n < 2^56 at high
  obtain ⟨want, payload⟩ := normalized_guard_result negative n scale low high finite
  let e := s.read (.Regidx 15)
  let scaled := (e + (-1#64)) <<< (52 : Nat)
  change (scale+3)*2^52 + sig < 2^63 at payload
  have fit := Nat.lt_trans payload (by decide : 2^63 < 2^64)
  have rNat : (roundGuardWord w).toNat = sig := guardParts w high
  have expNat : scaled.toNat = (scale+3)*2^52 :=
    expPart e scale exponentValue (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit)
  have sum : (scaled + roundGuardWord w).toNat = (scale+3)*2^52 + sig := by
    rw [BitVec.toNat_add, expNat, rNat, Nat.mod_eq_of_lt fit]
  have packed := packWord (scaled + roundGuardWord w) (s.read (.Regidx 28)) _ negative sum signValue payload
  have bits : finishWord s = (roundUnits negative (n * 2^scale)).1 := by
    unfold finishWord
    exact packed.trans (by simpa only [sig, Nat.add_assoc] using (congrArg Prod.fst want).symm)
  have flags : finishFlags s = s.read (.Regidx 12) |||
      (if (roundUnits negative (n * 2^scale)).2.inexact then 1#64 else 0) := by
    rw [want]
    exact flagsPart s
  exact ⟨bits, flags⟩

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.finish_reference
