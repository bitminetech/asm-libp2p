import Proofs.BehaviourPenaltyUnits
import Proofs.DecayX86_64Encoding
import X86.Semantics

namespace Libp2p.BehaviourPenalty.X86_64

open X86 X86.SoftFloat

set_option maxRecDepth 100000
set_option maxHeartbeats 1200000

theorem signedConvert_value (w : Word) (nonnegative : w.getLsbD 63 = false) :
    (i2f binary64 true 0 w).1 = (roundedCount w).1 := by
  by_cases zero : w = 0#64
  · subst w
    decide +kernel
  have nz : w.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  have numeric := Libp2p.Decay.X86_64.roundPack_value false w.toNat nz 0
  have exactUnits := (dyadicUnitsRound false w.toNat 1074).1
  have signedCase : i2f binary64 true 0 w = roundPack binary64 0 false w.toNat 0 := by
    have high : w[63] = false := by simpa using nonnegative
    simp [i2f, high, zero]
  rw [signedCase, numeric]
  exact exactUnits

private theorem safeExponent (n : Nat) (nonzero : n ≠ 0) (bound : n < 2^64) :
    (Int.ofNat n.log2 - 52 + 1074).toNat * 2^52 + (countSignificand n).1 < 2047 * 2^52 := by
  let k := (n.log2 : Int) - 52
  change (k + 1074).toNat * 2^52 + (countSignificand n).1 < 2047 * 2^52
  have logBound : n.log2 < 64 := (Nat.log2_lt nonzero).2 bound
  have expBound : (k + 1074).toNat < 1086 := by
    dsimp [k]
    omega
  have qUpper := countPrecision (count := BitVec.ofNat 64 n)
    (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using nonzero)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] at qUpper
  omega

private theorem precision_flag (r : Nat) :
    (if r == 0 then 0#32 else 0x20#32) = (if r != 0 then 0x20#32 else 0#32) := by
  by_cases h : r = 0 <;> simp [h]

theorem roundProjections (n : Nat) (k : Int) (output : Nat × Bool)
    (same : (let (q, r, h) := shiftOut n k
       (if roundsUp 0 false q r h then q + 1 else q, r != 0)) = output) :
    ((if roundsUp 0 false (shiftOut n k).1 (shiftOut n k).2.1 (shiftOut n k).2.2
      then (shiftOut n k).1 + 1 else (shiftOut n k).1) = output.1) ∧
        ((shiftOut n k).2.1 != 0) = output.2 := by
  generalize resume : shiftOut n k = triple at same ⊢
  obtain ⟨q, r, h⟩ := triple
  exact ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

theorem roundPack_flags (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) :
    let normalized : Int := ((m.log2 + 1 : Nat) : Int) - ((f.mw : Nat) + 1 : Int)
    let tiny : Int := 1 - (bias f : Int) - (f.mw : Int) - e
    let qr := shiftOut m (max normalized tiny)
    let up := if roundsUp rc neg qr.1 qr.2.1 qr.2.2 then qr.1 + 1 else qr.1
    let exp : Nat :=
      if tiny ≤ normalized then (e + normalized + (f.mw : Int) + (bias f : Int) - 1).toNat else 0
    let normalQR := shiftOut m normalized
    let normalUp := if roundsUp rc neg normalQR.1 normalQR.2.1 normalQR.2.2 then
      normalQR.1 + 1 else normalQR.1
    let lead : Int := e + normalized + ((if normalUp == 2^(f.mw + 1) then f.mw + 1 else f.mw : Nat) : Int)
    (roundPack f rc neg m e).2 =
      if exp * 2^f.mw + up < (2^f.ew - 1) * 2^f.mw then
        if qr.2.1 == 0 then 0 else if lead < 1 - (bias f : Int) then 0x30 else 0x20
      else 0x28 := by
  let normalized : Int := ((m.log2 + 1 : Nat) : Int) - ((f.mw : Nat) + 1 : Int)
  let tiny : Int := 1 - (bias f : Int) - (f.mw : Int) - e
  dsimp only
  unfold roundPack
  dsimp only
  change _ = _
  generalize shiftEq : shiftOut m (max normalized tiny) = trip at *
  generalize normalEq : shiftOut m normalized = norm at *
  obtain ⟨q, r, half⟩ := trip
  obtain ⟨nq, nr, nh⟩ := norm
  dsimp only
  have secondIf {p : Prop} [Decidable p] (x y : Word × BitVec 32) :
      (if p then x else y).2 = (if p then x.2 else y.2) := by
    by_cases h : p <;> simp [h]
  simp only [secondIf]

private theorem extractRoundPackFlag (n : Nat) :
    let k := (n.log2 : Int) - 52
    let qr := shiftOut n k
    let q := if roundsUp 0 false qr.1 qr.2.1 qr.2.2 then qr.1 + 1 else qr.1
    (roundPack binary64 0 false n 0).2 =
      if (k + 1074).toNat * 2^52 + q < 2047 * 2^52 then
        if qr.2.1 == 0 then 0
        else if k + ((if q == 2^53 then 53 else 52 : Nat) : Int) < -1022 then 0x30 else 0x20
      else 0x28 := by
  let k := (n.log2 : Int) - 52
  dsimp only
  have normal : (-1074 : Int) ≤ k := by dsimp [k]; omega
  have parts : (((n.log2 + 1 : Nat) : Int) - ((binary64.mw : Nat) + 1 : Int)) = k := by
    change ((n.log2 + 1 : Nat) : Int) - 53 = k
    dsimp [k]
    omega
  rw [roundPack_flags]
  rw [parts]
  have mw : binary64.mw = 52 := rfl
  have bias64 : bias binary64 = 1023 := rfl
  have ew : binary64.ew = 11 := rfl
  have tiny : (-1022 : Int) - ((52 : Nat) : Int) - 0 = -1074 := rfl
  have minExp : (1 : Int) - ((1023 : Nat) : Int) = -1022 := rfl
  have normalExp : k + ((52 : Nat) : Int) + ((1023 : Nat) : Int) - 1 = k + 1074 := by omega
  have largestExp : (2 : Nat)^11 - 1 = 2047 := rfl
  have fiftyThree : (52 : Nat) + 1 = 53 := rfl
  simp only [mw, bias64, ew, minExp, tiny, largestExp, fiftyThree,
    if_pos normal, Int.max_eq_left normal, Int.zero_add]
  rw [normalExp]

private theorem roundPackCount_flag (n : Nat) (nonzero : n ≠ 0) (bound : n < 2^64) :
    (roundPack binary64 0 false n 0).2 =
      if (countSignificand n).2 then 0x20#32 else 0#32 := by
  let k := (n.log2 : Int) - 52
  have rounded := Libp2p.Decay.X86_64.roundedAt n nonzero k false
  have reference : Libp2p.Decay.round n k = countSignificand n := by
    by_cases fits : n.log2 ≤ 52
    · have left : k ≤ 0 := by dsimp [k]; omega
      have abs : (-k).toNat = 52 - n.log2 := by dsimp [k]; omega
      simp [countSignificand, fits, Libp2p.Decay.round, left, abs]
    · have shift : k = ((n.log2 - 52 : Nat) : Int) := by dsimp [k]; omega
      simp [shift, countSignificand, fits, decayRound_nearest]
  rw [reference] at rounded
  rw [extractRoundPackFlag]
  obtain ⟨q, r⟩ := roundProjections n k (countSignificand n) rounded
  rw [q]
  have sumBound := safeExponent n nonzero bound
  have safe : (k + 1074).toNat * 2^52 + (countSignificand n).1 < 2047 * 2^52 := sumBound
  rw [if_pos safe]
  rw [← r]
  have normalRounded : ¬ k + ((if (countSignificand n).1 == 2 ^ 53 then 53 else 52 : Nat) : Int) < -1022 := by
    dsimp [k]
    split <;> omega
  rw [if_neg normalRounded]
  exact precision_flag (shiftOut n k).2.1

theorem signedConvert_flags (w : Word) (nonnegative : w.getLsbD 63 = false) :
    (i2f binary64 true 0 w).2 =
      if (roundedCount w).2.inexact then 0x20#32 else 0#32 := by
  by_cases zero : w = 0#64
  · subst w
    decide +kernel
  have nz : w.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  have signedCase : i2f binary64 true 0 w = roundPack binary64 0 false w.toNat 0 := by
    have high : w[63] = false := by simpa using nonnegative
    simp [i2f, high, zero]
  rw [signedCase, roundPackCount_flag _ nz w.isLt, countValue nz]

theorem countHighWord (w : Word) (top : w.getLsbD 63 = true) :
    let jam := (w >>> (1 : Nat)) ||| (w &&& 1#64)
    let (sig, inexact) := countSignificand w.toNat
    let carry := sig = 2^53
    let encodedExp := 1085 + if carry then 2 else 1
    let encodedFrac := (if carry then sig / 2 else sig) - 2^52
    jam.getLsbD 63 = false ∧
      roundedCount jam = (encode false (encodedExp - 1) encodedFrac, {inexact}) ∧
      roundedCount w = (encode false encodedExp encodedFrac, {inexact}) := by
  let jam := (w >>> (1 : Nat)) ||| (w &&& 1#64)
  have half : jam.toNat = halfJam w.toNat := halfJam_bits w
  have topLower : 2^63 ≤ w.toNat := by
    apply Nat.le_of_not_gt
    intro h
    have clear : w.getLsbD 63 = false := Nat.testBit_lt_two_pow h
    rw [clear] at top
    contradiction
  have wnz : w.toNat ≠ 0 := by omega
  have jLt : jam.toNat < 2^63 := half ▸ halfJam_nonnegative w
  have jGe : 2^62 ≤ jam.toNat := by
    rw [half, halfJam]
    omega
  have jnz : jam.toNat ≠ 0 := by omega
  have jw : jam.toNat.log2 = 62 := by
    have low := (Nat.le_log2 jnz).2 jGe
    have high := (Nat.log2_lt jnz).2 jLt
    omega
  have ww : w.toNat.log2 = 63 := by
    have low := (Nat.le_log2 wnz).2 topLower
    have high := (Nat.log2_lt wnz).2 w.isLt
    omega
  have same : countSignificand jam.toNat = countSignificand w.toNat := by
    simp only [countSignificand, jw, ww, show ¬ (62 : Nat) ≤ 52 by decide,
      show ¬ (63 : Nat) ≤ 52 by decide, if_false]
    change nearest jam.toNat 10 = nearest w.toNat 11
    rw [half]
    exact halfJam_nearest w.toNat
  have signEq : jam.getLsbD 63 = false := Nat.testBit_lt_two_pow jLt
  simp only [show ((w >>> (1 : Nat)) ||| (w &&& 1#64)) = jam from rfl]
  rw [countValue jnz, countValue wnz, same, jw, ww, signEq]
  rcases countSignificand w.toNat with ⟨q, ix⟩
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem positiveFields (e f : Nat) (live : 0 < e) (finite : e < 2047) (frac : f < 2^52) :
    let x := encode false e f
    binary64.sign x = false ∧ binary64.isNaN x = false ∧ binary64.isInf x = false ∧
      binary64.isZero x = false ∧ binary64.isDenormal x = false ∧
      sig binary64 x = (f + 2^52, (e : Int) - 1075) := by
  let x := encode false e f
  obtain ⟨sgn, expo, mant⟩ := encode_positive e f (by omega) frac
  have xp : (binary64.expo x).toNat = e := by
    rw [Fmt.expo, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    change (x.toNat >>> 52) &&& (2^11 - 1) = e
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    exact expo
  have fp : (binary64.mant x).toNat = f := by
    rw [Fmt.mant, BitVec.toNat_and]
    change x.toNat &&& (2^52 - 1) = f
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact mant
  have expNotZero : (binary64.expo x == 0) = false := by
    simp [beq_eq_false_iff_ne, ← BitVec.toNat_inj, xp, show e ≠ 0 by omega]
  have expNotSpecial : (binary64.expo x == ((1 <<< binary64.ew) - 1)) = false := by
    have top : (((1 <<< binary64.ew) - 1 : BitVec 64)).toNat = 2047 := by decide +kernel
    apply beq_eq_false_iff_ne.mpr
    intro bad
    have size := congrArg BitVec.toNat bad
    rw [xp, top] at size
    omega
  have xNonzero : binary64.isZero x = false := by
    unfold Fmt.isZero Fmt.mag
    have xNat : x.toNat = e * 2^52 + f := by
      dsimp only [x, encode]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e * 2^52 + f < 2^64 by omega)]
    have mag : ((x &&& ((1 <<< (binary64.ew + binary64.mw)) - 1)).toNat) = x.toNat := by
      rw [BitVec.toNat_and]
      change x.toNat &&& (2^63 - 1) = x.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by rw [xNat]; omega)]
    apply beq_eq_false_iff_ne.mpr
    intro bad
    have size := congrArg BitVec.toNat bad
    rw [mag, xNat] at size
    change e * 2^52 + f = 0 at size
    omega
  change binary64.sign x = false ∧ binary64.isNaN x = false ∧ binary64.isInf x = false ∧
    binary64.isZero x = false ∧ binary64.isDenormal x = false ∧
    sig binary64 x = (f + 2^52, (e : Int) - 1075)
  refine ⟨sgn, ?_, ?_, xNonzero, ?_, ?_⟩
  · simp only [Fmt.isNaN, expNotSpecial, Bool.false_and]
  · simp only [Fmt.isInf, expNotSpecial, Bool.false_and]
  · simp only [Fmt.isDenormal, expNotZero, Bool.false_and]
  · unfold sig
    rw [xp, fp]
    rw [if_neg (by simp [show e ≠ 0 by omega])]
    change (f + 2^52, (e : Int) - 1023 - 52) = _
    congr 1
    omega

attribute [local irreducible] roundPack roundedCount

private theorem normalSelfAdd (format : Fmt) (x : Word) (m : Nat) (e : Int)
    (nonzero : 0 < m)
    (sgn : format.sign x = false) (nan : format.isNaN x = false)
    (inf : format.isInf x = false) (zero : format.isZero x = false)
    (denormal : format.isDenormal x = false) (unpack : sig format x = (m, e)) :
    faddsub format 0 false x x = roundPack format 0 false (m + m) e := by
  unfold faddsub
  simp only [sgn, nan, inf, zero, denormal, Bool.false_or, Bool.false_and,
    Bool.false_eq_true, if_false, unpack, bne_self_eq_false]
  have zeroShift : m <<< (0 : Nat) = m := Nat.shiftLeft_zero
  have d : e - e = 0 := Int.sub_self e
  have lt : ¬ (↑m + ↑m : Int) < 0 := by omega
  have ne : (↑m + ↑m : Int) ≠ 0 := by omega
  have abs : (↑m + ↑m : Int).natAbs = m + m := by omega
  have logBound : (0 : Nat) ≤ format.mw + 3 := Nat.zero_le _
  simp only [d, Int.toNat_zero, Int.le_refl, zeroShift, if_true]
  simp only [Int.natAbs_zero, Nat.zero_le, if_pos]
  simp only [beq_iff_eq, if_neg ne, abs]
  have signOut : decide ((↑m + ↑m : Int) < 0) = false := decide_eq_false lt
  rw [signOut]
  generalize result : roundPack format 0 false (m + m) e = pair
  cases pair with
  | mk val flags =>
    change (val, flags ||| 0#32) = (val, flags)
    rw [BitVec.or_zero]



private theorem positiveSelfAdd (e f : Nat) (live : 0 < e) (bound : e < 2046) (frac : f < 2^52) :
    let x := encode false e f
    faddsub binary64 0 false x x = roundPack binary64 0 false
      (f + 2^52 + (f + 2^52)) ((e : Int) - 1075) := by
  obtain ⟨sgn, nan, inf, zero, denormal, unpack⟩ :=
    positiveFields e f live (by omega) frac
  exact normalSelfAdd binary64 _ _ _ (by omega) sgn nan inf zero denormal unpack

private theorem doubleRoundValue (e f : Nat) (live : 0 < e) (bound : e < 2046) (frac : f < 2^52) :
    (roundPack binary64 0 false (f + 2^52 + (f + 2^52)) ((e : Int) - 1075)).1 =
      encode false (e + 1) f := by
  let coeff := f + 2^52 + (f + 2^52)
  let power := (e : Int) - 1075
  have signedZero : ¬ f + 2^52 + (f + 2^52) = 0 := by omega
  have top : coeff.log2 = 53 := by
    have low : 2^53 ≤ coeff := by dsimp only [coeff]; omega
    have high : coeff < 2^54 := by dsimp only [coeff]; omega
    have nzCoeff : coeff ≠ 0 := signedZero
    have a : 53 ≤ coeff.log2 := (Nat.le_log2 nzCoeff).2 low
    have b : coeff.log2 < 54 := (Nat.log2_lt nzCoeff).2 high
    omega
  have value := Libp2p.Decay.X86_64.roundPack_value false coeff signedZero power
  have quantized : Libp2p.Decay.round coeff 1 = (f + 2^52, false) := by
    rw [show (1 : Int) = ((1 : Nat) : Int) by rfl, decayRound_nearest]
    unfold nearest
    dsimp only
    change (coeff / 2 + (if 2 * (coeff % 2) > 2 ∨
      2 * (coeff % 2) = 2 ∧ (coeff / 2) % 2 = 1 then 1 else 0), coeff % 2 != 0) = _
    have div : coeff / 2 = f + 2^52 := by dsimp only [coeff]; omega
    have mod : coeff % 2 = 0 := by dsimp only [coeff]; omega
    simp [div, mod]
  rw [value]
  unfold Libp2p.Decay.roundProduct
  rw [if_neg signedZero]
  dsimp only
  rw [top]
  have quantum : max (-1074) (power + Int.ofNat 53 - 52) = power + 1 := by
    have eq : power + Int.ofNat 53 - 52 = power + 1 := by change power + 53 - 52 = _; omega
    rw [eq, Int.max_eq_right]
    dsimp [power]
    omega
  rw [quantum, show power + 1 - power = 1 by omega, quantized]
  dsimp only
  rw [if_neg (show ¬ (power + 1 = -1074 ∧ f + 2^52 < 2^52) by omega),
    if_neg (show ¬ 2^53 ≤ f + 2^52 by omega)]
  have exp : power + 1 + 1075 = ((e + 1 : Nat) : Int) := by dsimp [power]; omega
  rw [exp, if_neg (show ¬ ((e + 1 : Nat) : Int) ≥ 2047 by omega)]
  simp only [if_neg (show ¬ 2^53 ≤ f + 2^52 by omega), Int.toNat_natCast, Nat.add_sub_cancel]
  rfl

private theorem doubleRoundFlags (e f : Nat) (live : 0 < e) (bound : e < 2046) (frac : f < 2^52) :
    (roundPack binary64 0 false (f + 2^52 + (f + 2^52)) ((e : Int) - 1075)).2 = 0 := by
  let coeff := f + 2^52 + (f + 2^52)
  let power := (e : Int) - 1075
  have signedZero : ¬ f + 2^52 + (f + 2^52) = 0 := by omega
  have top : coeff.log2 = 53 := by
    have low : 2^53 ≤ coeff := by dsimp only [coeff]; omega
    have high : coeff < 2^54 := by dsimp only [coeff]; omega
    have nzCoeff : coeff ≠ 0 := signedZero
    have a : 53 ≤ coeff.log2 := (Nat.le_log2 nzCoeff).2 low
    have b : coeff.log2 < 54 := (Nat.log2_lt nzCoeff).2 high
    omega
  have quantized : Libp2p.Decay.round coeff 1 = (f + 2^52, false) := by
    rw [show (1 : Int) = ((1 : Nat) : Int) by rfl, decayRound_nearest]
    unfold nearest
    dsimp only
    change (coeff / 2 + (if 2 * (coeff % 2) > 2 ∨
      2 * (coeff % 2) = 2 ∧ (coeff / 2) % 2 = 1 then 1 else 0), coeff % 2 != 0) = _
    have div : coeff / 2 = f + 2^52 := by dsimp only [coeff]; omega
    have mod : coeff % 2 = 0 := by dsimp only [coeff]; omega
    simp [div, mod]
  change (roundPack binary64 0 false coeff power).2 = 0
  rw [roundPack_flags]
  have numer : ((coeff.log2 + 1 : Nat) : Int) - ((binary64.mw : Nat) + 1 : Int) = 1 := by
    rw [top]
    decide +kernel
  have tiny : 1 - (bias binary64 : Int) - (binary64.mw : Int) - power ≤ 1 := by
    change (1 : Int) - 1023 - 52 - power ≤ 1
    dsimp [power]
    omega
  have exponent : (power + 1 + (binary64.mw : Int) + (bias binary64 : Int) - 1).toNat = e := by
    change (power + 1 + 52 + 1023 - 1).toNat = e
    dsimp [power]
    omega
  simp only [numer, if_pos tiny, Int.max_eq_left tiny, exponent]
  have rounded := Libp2p.Decay.X86_64.roundedAt coeff signedZero 1 false
  rw [quantized] at rounded
  obtain ⟨r, exactRound⟩ := roundProjections coeff 1 _ rounded
  dsimp only at r exactRound
  have exactRem : (shiftOut coeff 1).2.1 = 0 := by
    apply Decidable.byContradiction
    intro hn
    have h : ((shiftOut coeff 1).2.1 != 0) = true := by simp [hn]
    rw [h] at exactRound
    contradiction
  rw [r, exactRem]
  have under : e * 2^binary64.mw + (f + 2^52) < (2^binary64.ew - 1) * 2^binary64.mw := by
    change e * 2^52 + (f + 2^52) < 2047 * 2^52
    omega
  rw [if_pos under]
  rfl

attribute [local irreducible] faddsub i2f

private theorem signedConvert_value_from (w out : Word) (flags : Exceptions)
    (nonnegative : w.getLsbD 63 = false) (result : roundedCount w = (out, flags)) :
    (i2f binary64 true 0 w).1 = out := by
  rw [signedConvert_value w nonnegative, result]

theorem unsignedHigh (w : Word) (top : w.getLsbD 63 = true) :
    let jam := (w >>> (1 : Nat)) ||| (w &&& 1#64)
    let first := i2f binary64 true 0 jam
    let final := faddsub binary64 0 false first.1 first.1
    final.1 = (roundedCount w).1 ∧
      first.2 ||| final.2 = (if (roundedCount w).2.inexact then 0x20#32 else 0#32) := by
  let jam := (w >>> (1 : Nat)) ||| (w &&& 1#64)
  have branch := countHighWord w top
  dsimp only at branch
  generalize hx : countSignificand w.toNat = pair at branch
  obtain ⟨q, ix⟩ := pair
  rcases branch with ⟨signClear, halfEq, fullEq⟩
  let e := 1085 + if q = 2^53 then 2 else 1
  let f := (if q = 2^53 then q / 2 else q) - 2^52
  have bound : 0 < e - 1 ∧ e - 1 < 2046 := by dsimp [e]; split <;> omega
  have nz : w.toNat ≠ 0 := by
    intro h
    have z : w = 0#64 := BitVec.eq_of_toNat_eq h
    simp [z] at top
  have quad := countPrecision nz
  rw [hx] at quad
  dsimp only at quad
  have d : f < 2^52 := by dsimp [f]; split <;> omega
  have eRecover : (e - 1) + 1 = e := by omega
  have inputFlags := signedConvert_flags jam signClear
  have halfPair : roundedCount jam = (encode false (e - 1) f, {inexact := ix}) := halfEq
  have wordEq : (i2f binary64 true 0 jam).1 = encode false (e - 1) f :=
    signedConvert_value_from jam _ _ signClear halfPair
  have flagEq : (i2f binary64 true 0 jam).2 = if ix then 0x20#32 else 0#32 := by
    rw [inputFlags]
    exact congrArg (fun p : Word × Exceptions => if p.2.inexact then 0x20#32 else 0#32) halfPair
  dsimp only
  rw [show (w >>> (1 : Nat) ||| w &&& 1#64) = jam from rfl, wordEq, flagEq, fullEq]
  change (faddsub binary64 0 false (encode false (e - 1) f) (encode false (e - 1) f)).1 =
    encode false e f ∧
    (if ix then 0x20#32 else 0#32) |||
    (faddsub binary64 0 false (encode false (e - 1) f) (encode false (e - 1) f)).2 =
    (if ix then 0x20#32 else 0#32)
  rw [positiveSelfAdd _ _ bound.1 bound.2 d, doubleRoundValue _ _ bound.1 bound.2 d,
    doubleRoundFlags _ _ bound.1 bound.2 d, eRecover]
  exact ⟨rfl, BitVec.or_zero⟩

#print axioms signedConvert_value
#print axioms signedConvert_flags
#print axioms unsignedHigh

end Libp2p.BehaviourPenalty.X86_64
