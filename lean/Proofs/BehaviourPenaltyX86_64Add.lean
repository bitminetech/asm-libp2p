import Proofs.BehaviourPenaltyX86_64AddAlign
import Proofs.BehaviourPenaltyARM64Add

namespace Libp2p.BehaviourPenalty.X86_64

open X86.SoftFloat
open Libp2p.BehaviourPenalty.ARM64 (signedCoeff coefficient scale coefficient_sign coefficient_abs)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem fields (x : Word) :
    (binary64.expo x).toNat = exponent x ∧ (binary64.mant x).toNat = fraction x := by
  constructor
  · rw [Fmt.expo, BitVec.toNat_and, BitVec.toNat_ushiftRight]
    change (x.toNat >>> 52) &&& (2^11 - 1) = exponent x
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    rfl
  · rw [Fmt.mant, BitVec.toNat_and]
    change x.toNat &&& (2^52 - 1) = fraction x
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl

private theorem wordEquality (a b : Word) : (a == b) = (a.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.toNat_inj]

private theorem modelFlags (x : Word) :
    binary64.isNaN x = isNaN x ∧ binary64.isInf x = isInfinity x ∧
    binary64.isDenormal x = isSubnormal x ∧ binary64.isSNaN x = isSignaling x := by
  have bits := fields x
  have eMax : (((1 <<< binary64.ew) - 1 : Word)).toNat = 2047 := by decide +kernel
  have bne (a b : Word) : (a != b) = (a.toNat != b.toNat) := by
    simp only [bne, wordEquality]
  have n : binary64.isNaN x = isNaN x := by
    simp only [Fmt.isNaN, isNaN, wordEquality, bne, bits.1, bits.2, eMax]
    rfl
  have quiet : (!x.getLsbD 51) = decide (fraction x < 2^51) := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    have eq : x.toNat / 2^51 % 2 = fraction x / 2^51 :=
      (Nat.mod_mul_right_div_self x.toNat (2^51) 2).symm
    refine (congrArg (fun q : Nat => !(decide (q = 1))) eq).trans ?_
    have bound : fraction x < 2^52 := Nat.mod_lt _ (by decide)
    have qBound : fraction x / 2^51 < 2 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^51)).2 bound
    by_cases small : fraction x < 2^51
    · have zero := Nat.div_eq_of_lt small
      simp [zero, small]
    · have one : fraction x / 2^51 = 1 := Nat.le_antisymm (Nat.le_of_lt_succ qBound)
        ((Nat.le_div_iff_mul_le (by decide : 0 < 2^51)).2 (by omega))
      simp [one, small]
  exact ⟨n, by simp only [Fmt.isInf, isInfinity, wordEquality, bits.1, bits.2, eMax]; rfl,
    by simp only [Fmt.isDenormal, isSubnormal, wordEquality, bne, bits.1, bits.2]; rfl,
    by
      unfold Fmt.isSNaN isSignaling
      rw [n]
      change (isNaN x && (!x.getLsbD 51)) = _
      rw [quiet]⟩

private theorem unpack (x : Word) :
    sig binary64 x = (coefficient x, (scale x : Int) - 1074) := by
  obtain ⟨e, f⟩ := fields x
  unfold sig coefficient scale
  rw [e, f]
  by_cases zero : exponent x = 0
  · simp only [zero, beq_self_eq_true, if_true, Nat.zero_sub]
    rfl
  · simp only [beq_iff_eq, if_neg zero]
    change (fraction x + 2^52, (exponent x : Int) - 1023 - 52) =
      (2^52 + fraction x, ((exponent x - 1 : Nat) : Int) - 1074)
    exact Prod.ext (Nat.add_comm _ _) (by omega)

private theorem isZero_coeff (x : Word) : binary64.isZero x = (coefficient x == 0) := by
  have raw : (x &&& ((1 <<< (binary64.ew + binary64.mw)) - 1)).toNat =
      (exponent x)*2^52 + fraction x := by
    rw [BitVec.toNat_and]
    change x.toNat &&& (2^63-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have modDiv : x.toNat % 2^63 / 2^52 = exponent x :=
      Nat.mod_mul_right_div_self x.toNat (2^52) 2048
    have modMod : x.toNat % 2^63 % 2^52 = fraction x :=
      Nat.mod_mod_of_dvd x.toNat ⟨2048, rfl⟩
    have splitWord := Nat.mod_add_div (x.toNat % 2^63) (2^52)
    rw [modDiv, modMod] at splitWord
    rw [← splitWord, Nat.mul_comm, Nat.add_comm]
  unfold Fmt.isZero Fmt.mag
  rw [wordEquality, raw]
  change ((exponent x * 2^52 + fraction x) == 0) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, coefficient]
  split <;> omega

def operandFlag (x : Word) : BitVec 32 := if isSubnormal x then fDE else 0

private theorem lane64 (x : Word) : x &&& ((1 <<< binary64.w) - 1) = x := by
  have lane : ((1 <<< binary64.w) - 1 : Word) = BitVec.allOnes 64 := by decide +kernel
  rw [lane, BitVec.and_allOnes]

private theorem inf_word (x : Word) (inf : isInfinity x = true) :
    (if sign x then (1 <<< (binary64.ew + binary64.mw) : Word) else 0) |||
      (((1 <<< binary64.ew) - 1) <<< binary64.mw) = x := by
  have h : exponent x = 2047 ∧ fraction x = 0 := by
    simpa only [isInfinity, Bool.and_eq_true, beq_iff_eq] using inf
  have raw := encode_original x
  rw [h.1, h.2] at raw
  cases sx : sign x <;> rw [sx] at raw
  · exact raw
  · exact raw

private theorem finite_scale (w : Word) (finite : exponent w ≠ 2047) : scale w < 2046 := by
  have bound : exponent w < 2048 := Nat.mod_lt _ (by decide)
  unfold scale
  omega

private theorem coeff_max (w : Word) : coefficient w < 2^53 := by
  have frac : fraction w < 2^52 := Nat.mod_lt _ (by decide)
  unfold coefficient
  split <;> omega

private theorem normal_coeff (w : Word) (scaled : 0 < scale w) :
    2^52 ≤ coefficient w := by
  have e : exponent w ≠ 0 := by
    intro zero
    simp [scale, zero] at scaled
  simp [coefficient, e]

private theorem zero_bits (b : Word) (zero : coefficient b = 0) :
    exponent b = 0 ∧ fraction b = 0 := by
  unfold coefficient at zero
  split at zero <;> omega

private def appendFlags (result : Word × BitVec 32) (flags : BitVec 32) :
    Word × BitVec 32 := (result.1, result.2 ||| flags)

private theorem append_case (isZero : Bool) (de : BitVec 32) (num : Word × BitVec 32) :
    (if isZero then (0, de) else let (v, fl) := num; (v, fl ||| de)) =
      appendFlags (if isZero then (0, 0) else num) de := by
  cases isZero
  · cases num
    rfl
  · change (0, de) = (0, 0#32 ||| de)
    exact congrArg (Prod.mk (0#64)) (show (0#32 ||| de) = de from BitVec.zero_or).symm

private theorem roundUnits_no_invalid (s : Bool) (n : Nat) : (roundUnits s n).2.invalid = false := by
  unfold roundUnits
  split
  · rfl
  · dsimp only
    split <;> split <;> rfl

attribute [local irreducible] roundPack roundUnits

private def finishAt (v : Int) (e : Int) (de : BitVec 32) : Word × BitVec 32 :=
  appendFlags (if v == 0 then (0, 0) else roundPack binary64 0 (v < 0) v.natAbs e) de

private def finish (s t : Bool) (triple : Nat × Nat × Int) (de : BitVec 32) :=
  finishAt (signedCoeff s triple.1 + signedCoeff t triple.2.1) triple.2.2 de

private def align (m n k l : Nat) : Nat × Nat × Int :=
  let d := (k : Int) - l
  if d.natAbs ≤ 55 then
    (if 0 ≤ d then (m <<< d.toNat, n, (l : Int)-1074)
     else (m, n <<< d.natAbs, (k : Int)-1074))
  else if 0 < d then (m <<< 3, 1, (k : Int)-1074-3)
  else (1, n <<< 3, (l : Int)-1074-3)

private def expect (v : Int) (de : BitVec 32) : Word × BitVec 32 :=
  let result := roundUnits (v < 0) v.natAbs
  appendFlags (result.1, x86RoundFlags result.2) de

private theorem expect_flip (s t : Bool) (m n k l : Nat) (de : BitVec 32) :
    expect (signedCoeff t (n*2^l) + signedCoeff s (m*2^k)) de =
      expect (signedCoeff s (m*2^k) + signedCoeff t (n*2^l)) de :=
  congrArg (fun v => expect v de) (Int.add_comm _ _)

private theorem finish_close (s t : Bool) (m n k l : Nat) (de : BitVec 32) (ord : l ≤ k) :
    finish s t (m <<< (k-l), n, (l : Int)-1074) de =
      expect (signedCoeff s (m*2^k) + signedCoeff t (n*2^l)) de := by
  have e := align_close s t m n k l ord
  exact congrArg (fun p => appendFlags p de) e

private theorem finish_far (s t : Bool) (m n k l : Nat) (de : BitVec 32)
    (d : l+55 < k) (mMin : 2^52 ≤ m) (mMax : m < 2^53) (nMax : n < 2^53)
    (nPos : 0 < n) (finite : k < 2046) :
    finish s t (m <<< 3, 1, (k : Int)-1074-3) de =
      expect (signedCoeff s (m*2^k) + signedCoeff t (n*2^l)) de := by
  have exponentEq : (k : Int)-1074-3 = ((k-3 : Nat) : Int)-1074 := by omega
  rw [exponentEq]
  have e := align_far s t m n k l d mMin mMax nMax nPos finite
  exact congrArg (fun p => appendFlags p de) e

private theorem finish_swap (s t : Bool) (x y : Nat) (e : Int) (de : BitVec 32) :
    finish s t (x, y, e) de = finish t s (y, x, e) de := by
  exact congrArg (fun v => finishAt v e de) (Int.add_comm (signedCoeff s x) (signedCoeff t y))

private theorem aligned_correct (s t : Bool) (m n k l : Nat) (de : BitVec 32)
    (aPos : 0 < m) (bPos : 0 < n) (amax : m < 2^53) (bmax : n < 2^53)
    (am : 0 < k → 2^52 ≤ m) (bn : 0 < l → 2^52 ≤ n) (aScale : k < 2046) (bScale : l < 2046) :
    finish s t (align m n k l) de = expect (signedCoeff s (m*2^k) + signedCoeff t (n*2^l)) de := by
  let d := (k : Int) - l
  change finish s t (if d.natAbs ≤ 55 then
      (if 0 ≤ d then (m <<< d.toNat, n, (l : Int)-1074)
       else (m, n <<< d.natAbs, (k : Int)-1074))
      else if 0 < d then (m <<< 3, 1, (k : Int)-1074-3)
      else (1, n <<< 3, (l : Int)-1074-3)) de = _
  by_cases ordered : l ≤ k
  · have dPos : 0 ≤ d := by dsimp [d]; omega
    have dNat : d.natAbs = k-l := by dsimp [d]; omega
    have dt : d.toNat = k-l := by dsimp [d]; omega
    by_cases close : d.natAbs ≤ 55
    · rw [if_pos close, if_pos dPos, dt]
      exact finish_close s t m n k l de ordered
    · have strict : 0 < d := by omega
      rw [if_neg close, if_pos strict]
      exact finish_far s t m n k l de (by omega) (am (by omega)) amax bmax bPos aScale
  · have dNeg : ¬ 0 ≤ d := by dsimp [d]; omega
    have dn : d.natAbs = l-k := by dsimp [d]; omega
    by_cases close : d.natAbs ≤ 55
    · rw [if_pos close, if_neg dNeg, dn, finish_swap]
      exact (finish_close t s n m l k de (by omega)).trans (expect_flip s t m n k l de)
    · have nonpos : ¬ 0 < d := by omega
      rw [if_neg close, if_neg nonpos, finish_swap]
      exact (finish_far t s n m l k de (by omega) (bn (by omega)) bmax amax aPos bScale).trans
        (expect_flip s t m n k l de)

private def modelAlign (fraction m n : Nat) (k l : Int) : Nat × Nat × Int :=
  let d := k-l
  if d.natAbs ≤ fraction + 3 then
    if 0 ≤ d then (m <<< d.toNat, n, l) else (m, n <<< d.natAbs, k)
  else if 0 < d then (m <<< 3, 1, k-3)
  else (1, n <<< 3, l-3)

private def modelFinish (pack : Bool → Nat → Int → Word × BitVec 32) (sa sb : Bool)
    (parts : Nat × Nat × Int) (de : BitVec 32) : Word × BitVec 32 :=
  let (x,y,e) := parts
  let v := signedCoeff sa x + signedCoeff sb y
  if v == 0 then (0, de) else
    let (r, fl) := pack (v < 0) v.natAbs e
    (r, fl ||| de)

private def scalarCore (f : Fmt) (sa sb : Bool) (ma mb : Nat) (ea eb : Int) (de : BitVec 32) :
    Word × BitVec 32 :=
  modelFinish (roundPack f 0) sa sb (modelAlign f.mw ma mb ea eb) de

private theorem finiteShape_fmt (f : Fmt) (a b : Word) (m n : Nat) (k l : Int) (sa sb da : Bool)
    (aNaN : f.isNaN a = false) (bNaN : f.isNaN b = false)
    (aInf : f.isInf a = false) (bInf : f.isInf b = false)
    (az : f.isZero a = false) (bz : f.isZero b = false)
    (aDe : f.isDenormal a = da) (bDe : f.isDenormal b = false)
    (aSig : sig f a = (m,k)) (bSig : sig f b = (n,l))
    (aSigned : f.sign a = sa) (bSigned : f.sign b = sb) :
    faddsub f 0 false a b = scalarCore f sa sb m n k l (if da then fDE else 0) := by
  have bsign : (sb != false) = sb := by cases sb <;> rfl
  unfold faddsub
  simp only [aNaN, bNaN, aInf, bInf, az, bz, aDe, bDe, Bool.or_false, Bool.false_and,
    Bool.false_eq_true, if_false, aSig, bSig, aSigned, bSigned, bsign]
  rfl

private theorem model_align (m n k l : Nat) :
    modelAlign 52 m n ((k : Int)-1074) ((l : Int)-1074) = align m n k l := by
  have diff : (k : Int)-1074 - ((l : Int)-1074) = (k : Int)-l := by omega
  unfold modelAlign align
  dsimp only
  rw [diff]

private theorem model_finish (pack : Bool → Nat → Int → Word × BitVec 32) (sa sb : Bool)
    (parts : Nat × Nat × Int) (de : BitVec 32) :
    modelFinish pack sa sb parts de =
      let v := signedCoeff sa parts.1 + signedCoeff sb parts.2.1
      appendFlags (if v == 0 then (0,0) else pack (v<0) v.natAbs parts.2.2) de := by
  rcases parts with ⟨m,n,k⟩
  let v := signedCoeff sa m + signedCoeff sb n
  exact append_case (v == 0) de (pack (v<0) v.natAbs k)

private theorem core_effect (sa sb : Bool) (m n k l : Nat) (de : BitVec 32) :
    scalarCore binary64 sa sb m n ((k : Int)-1074) ((l : Int)-1074) de =
      finish sa sb (align m n k l) de :=
  (congrArg (fun xs => modelFinish (roundPack binary64 0) sa sb xs de) (model_align m n k l)).trans
    (model_finish (roundPack binary64 0) sa sb (align m n k l) de)

private theorem add_finite_nonzero (a b : Word) (aFinite : exponent a ≠ 2047)
    (bFinite : exponent b ≠ 2047) (aLive : coefficient a ≠ 0) (bLive : coefficient b ≠ 0)
    (bNormal : isSubnormal b = false) :
    let rounded := roundUnits (signedUnits a + signedUnits b < 0)
      (signedUnits a + signedUnits b).natAbs
    faddsub binary64 0 false a b = (rounded.1, x86RoundFlags rounded.2 ||| operandFlag a) := by
  have ea := modelFlags a
  have eb := modelFlags b
  have az : binary64.isZero a = false := by simp [isZero_coeff, aLive]
  have bz : binary64.isZero b = false := by simp [isZero_coeff, bLive]
  have aNaN : binary64.isNaN a = false := by simp [ea.1, isNaN, aFinite]
  have bNaN : binary64.isNaN b = false := by simp [eb.1, isNaN, bFinite]
  have aInf : binary64.isInf a = false := by simp [ea.2.1, isInfinity, aFinite]
  have bInf : binary64.isInf b = false := by simp [eb.2.1, isInfinity, bFinite]
  have bDe : binary64.isDenormal b = false := eb.2.2.1.trans bNormal
  have model := finiteShape_fmt binary64 a b (coefficient a) (coefficient b)
    ((scale a : Int)-1074) ((scale b : Int)-1074) (sign a) (sign b) (isSubnormal a)
    aNaN bNaN aInf bInf az bz ea.2.2.1 bDe (unpack a) (unpack b) rfl rfl
  exact model.trans ((core_effect _ _ _ _ _ _ _).trans (aligned_correct _ _ _ _ _ _ _ (Nat.pos_of_ne_zero aLive)
    (Nat.pos_of_ne_zero bLive) (coeff_max a) (coeff_max b) (normal_coeff a) (normal_coeff b)
    (finite_scale a aFinite) (finite_scale b bFinite)))

def addFlags (a : Word) (f : Exceptions) : BitVec 32 :=
  (if f.invalid then fIE else 0) ||| x86RoundFlags f ||| operandFlag a

private structure CountOperand (b : Word) : Prop where
  signClear : sign b = false
  bounded : exponent b < 2047
  regular : isSubnormal b = false
  notNaN : binary64.isNaN b = false
  notInfinity : binary64.isInf b = false
  notSignaling : binary64.isSNaN b = false
  notDenormal : binary64.isDenormal b = false

def AdditionCorrect (a b : Word) : Prop :=
  let expected := addCount .x86_64 a b
  faddsub binary64 0 false a b = (expected.1, addFlags a expected.2)

private theorem countOperand (b : Word) (positive : sign b = false) (finite : exponent b < 2047)
    (integer : exponent b = 0 → b = 0#64) : CountOperand b := by
  have bf := modelFlags b
  have bFinite' : exponent b ≠ 2047 := by omega
  have bNaN : binary64.isNaN b = false := by simp [bf.1, isNaN, bFinite']
  have bInf : binary64.isInf b = false := by simp [bf.2.1, isInfinity, bFinite']
  have bSnan : binary64.isSNaN b = false := by simp [bf.2.2.2, isSignaling, isNaN, bFinite']
  have bNormal : isSubnormal b = false := by
    by_cases zero : exponent b = 0
    · rw [integer zero]
      decide +kernel
    · simp [isSubnormal, zero]
  exact ⟨positive, finite, bNormal, bNaN, bInf, bSnan, bf.2.2.1.trans bNormal⟩

private theorem unit_coeff (w : Word) : units w = coefficient w * 2^(scale w) := rfl
private theorem signed_word (w : Word) : signedUnits w = signedCoeff (sign w) (units w) := rfl

private theorem nanModel (f : Fmt) (a b : Word) (h : f.isNaN a = true)
    (bquiet : f.isSNaN b = false) :
    faddsub f 0 false a b =
      ((a ||| (1 <<< (f.mw - 1))) &&& ((1 <<< f.w) - 1), if f.isSNaN a then fIE else 0) := by
  simp only [faddsub, h, if_true, bquiet, Bool.or_false]

private theorem specialModel (f : Fmt) (a b : Word)
    (an : f.isNaN a = false) (bn : f.isNaN b = false) (bi : f.isInf b = false)
    (bd : f.isDenormal b = false) :
    faddsub f 0 false a b =
      let sbit : Word := 1 <<< (f.ew + f.mw)
      let zs (s : Bool) : Word := if s then sbit else 0
      let de : BitVec 32 := if f.isDenormal a then fDE else 0
      let lane : Word := (1 <<< f.w) - 1
      if f.isInf a then (zs (f.sign a) ||| (((1 <<< f.ew) - 1) <<< f.mw), de)
      else if f.isZero a && f.isZero b then (zs (if f.sign a == f.sign b then f.sign a else false), 0)
      else if f.isZero b then (a &&& lane, de)
      else if f.isZero a then (b &&& lane, de)
      else faddsub f 0 false a b := by
  have neq (s : Bool) : (s != false) = s := by cases s <;> rfl
  conv => lhs; unfold faddsub
  simp only [an, bn, bi, bd, Bool.false_eq_true, if_false, Bool.and_false, Bool.or_false,
    neq, Nat.reduceBEq, beq_iff_eq]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · symm
          unfold faddsub
          simp only [Bool.false_eq_true, if_false, Bool.and_false,
            Bool.or_false, Nat.reduceBEq, beq_iff_eq, *]

private theorem add_nan (a b : Word) (bFacts : CountOperand b) (nan : isNaN a = true) :
    AdditionCorrect a b := by
  unfold AdditionCorrect
  have af := modelFlags a
  have bSnan := bFacts.notSignaling
  have denorm : isSubnormal a = false := by
    have both : exponent a = 2047 ∧ fraction a ≠ 0 := by
      simpa only [isNaN, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using nan
    have h := both.1
    simp [isSubnormal, h]
  rw [nanModel binary64 a b (af.1.trans nan) bSnan]
  unfold addCount
  simp only [nan, if_true, af.2.2.2]
  rw [lane64]
  unfold addFlags x86RoundFlags operandFlag
  simp [denorm]
  rfl

private theorem add_inf (a b : Word) (bFacts : CountOperand b)
    (inf : isInfinity a = true) : AdditionCorrect a b := by
  unfold AdditionCorrect
  have af := modelFlags a
  have bNaN := bFacts.notNaN
  have bInf := bFacts.notInfinity
  have bDenorm := bFacts.notDenormal
  have abSigns : binary64.sign a = sign a := rfl
  have nanFalse : isNaN a = false := by
    have both : exponent a = 2047 ∧ fraction a = 0 := by
      simpa only [isInfinity, Bool.and_eq_true, beq_iff_eq] using inf
    simp [isNaN, both.2]
  rw [specialModel binary64 a b (af.1.trans nanFalse) bNaN bInf bDenorm]
  unfold addCount
  simp only [nanFalse, Bool.false_eq_true, if_false, af.2.1, inf, if_true, abSigns, af.2.2.1]
  rw [inf_word a inf]
  simp [addFlags, x86RoundFlags, operandFlag]

private theorem add_two_zeros (a b : Word) (bFacts : CountOperand b)
    (nanFalse : isNaN a = false) (noInf : isInfinity a = false)
    (az : coefficient a = 0) (bz : coefficient b = 0) : AdditionCorrect a b := by
  unfold AdditionCorrect
  have af := modelFlags a
  have bNaN := bFacts.notNaN
  have bInf := bFacts.notInfinity
  have za : binary64.isZero a = true := by simp [isZero_coeff, az]
  have aUnit : signedUnits a = 0 := by simp [signed_word, unit_coeff, az, signedCoeff]
  have aNormal : isSubnormal a = false := by simp [isSubnormal, (zero_bits a az).2]
  have abSigns : binary64.sign a = sign a := rfl
  have bbSigns : binary64.sign b = false := bFacts.signClear
  have zb : binary64.isZero b = true := by simp [isZero_coeff, bz]
  have zero : Int.ofNat (units b) = 0 := by simp [unit_coeff, bz]
  rw [specialModel binary64 a b (af.1.trans nanFalse) bNaN bInf bFacts.notDenormal]
  unfold addCount
  simp only [nanFalse, Bool.false_eq_true, if_false, af.2.1, noInf,
    za, zb, Bool.true_and, if_true, abSigns, bbSigns,
    zero, aUnit, Int.zero_add]
  have zeroRound : roundUnits false 0 = (0, {}) :=
    roundUnits_exact_subnormal (by decide) false
  cases sign a <;> simp [addFlags, x86RoundFlags, operandFlag, aNormal, zeroRound] <;> rfl

private theorem add_old_zero (a b : Word) (bFacts : CountOperand b)
    (nanFalse : isNaN a = false) (noInf : isInfinity a = false)
    (az : coefficient a = 0) (bz : coefficient b ≠ 0) : AdditionCorrect a b := by
  unfold AdditionCorrect
  have af := modelFlags a
  have bNaN := bFacts.notNaN
  have bInf := bFacts.notInfinity
  have bDenorm := bFacts.notDenormal
  have za : binary64.isZero a = true := by simp [isZero_coeff, az]
  have aUnit : signedUnits a = 0 := by simp [signed_word, unit_coeff, az, signedCoeff]
  have aNormal : isSubnormal a = false := by simp [isSubnormal, (zero_bits a az).2]
  have bSign := bFacts.signClear
  have bFinite := bFacts.bounded
  have zb : binary64.isZero b = false := by simp [isZero_coeff, bz]
  have exactB := roundUnits_original b bFinite
  rw [bSign] at exactB
  rw [specialModel binary64 a b (af.1.trans nanFalse) bNaN bInf bFacts.notDenormal]
  unfold addCount
  simp only [nanFalse, Bool.false_eq_true, if_false, af.2.1, noInf,
    za, zb, Bool.true_and, if_true, af.2.2.1, aNormal, lane64, aUnit, Int.zero_add]
  have nonneg : decide (Int.ofNat (units b) < 0) = false :=
    decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
  rw [nonneg]
  change (b, 0#32) = ((roundUnits false (units b)).1, addFlags a (roundUnits false (units b)).2)
  rw [exactB]
  simp [addFlags, x86RoundFlags, operandFlag, aNormal]

private theorem add_count_zero (a b : Word) (bFacts : CountOperand b)
    (nanFalse : isNaN a = false) (noInf : isInfinity a = false) (finite : exponent a ≠ 2047)
    (az : coefficient a ≠ 0) (bz : coefficient b = 0) : AdditionCorrect a b := by
  unfold AdditionCorrect
  have af := modelFlags a
  have bNaN := bFacts.notNaN
  have bInf := bFacts.notInfinity
  have bDenorm := bFacts.notDenormal
  have za : binary64.isZero a = false := by simp [isZero_coeff, az]
  have zb : binary64.isZero b = true := by simp [isZero_coeff, bz]
  have bUnit : Int.ofNat (units b) = 0 := by simp [unit_coeff, bz]
  have aLive : units a ≠ 0 := by rw [unit_coeff]; exact Nat.mul_ne_zero az (Nat.ne_of_gt (Nat.two_pow_pos _))
  have exactA := roundUnits_original a (by
    have cap : exponent a < 2048 := Nat.mod_lt _ (by decide)
    omega)
  rw [specialModel binary64 a b (af.1.trans nanFalse) bNaN bInf bFacts.notDenormal]
  unfold addCount
  simp only [nanFalse, Bool.false_eq_true, if_false, af.2.1, noInf,
    Bool.false_and, za, zb, if_true, af.2.2.1, lane64,
    bUnit, Int.add_zero, signed_word a, coefficient_sign aLive, coefficient_abs, exactA]
  simp [addFlags, x86RoundFlags, operandFlag]

private theorem add_two_nonzero (a b : Word) (bFacts : CountOperand b)
    (nanFalse : isNaN a = false) (noInf : isInfinity a = false) (finite : exponent a ≠ 2047)
    (az : coefficient a ≠ 0) (bz : coefficient b ≠ 0) : AdditionCorrect a b := by
  unfold AdditionCorrect
  have bFinite' : exponent b ≠ 2047 := by have := bFacts.bounded; omega
  have bNormal := bFacts.regular
  have bSign := bFacts.signClear
  have raw := add_finite_nonzero a b finite bFinite' az bz bNormal
  rw [raw]
  unfold addCount
  simp only [nanFalse, noInf, Bool.false_eq_true, if_false]
  have invalid : ∀ s n, (roundUnits s n).2.invalid = false := roundUnits_no_invalid
  change _ = (_ : Word × BitVec 32)
  have bWord : signedUnits b = Int.ofNat (units b) := by simp [signed_word, signedCoeff, bSign]
  rw [bWord]
  simp only [addFlags, invalid, Bool.false_eq_true, if_false]
  have zero (v : BitVec 32) : ((0 : BitVec 32) ||| v) = v := BitVec.zero_or
  simp only [zero]

theorem faddsub_count (a b : Word) (bSign : sign b = false) (bFinite : exponent b < 2047)
    (bIntegral : exponent b = 0 → b = 0#64) : AdditionCorrect a b := by
  have bFacts := countOperand b bSign bFinite bIntegral
  cases nan : isNaN a with
  | true => exact add_nan a b bFacts nan
  | false =>
    cases inf : isInfinity a with
    | true => exact add_inf a b bFacts inf
    | false =>
      have finite : exponent a ≠ 2047 := by
        intro special
        by_cases f : fraction a = 0
        · simp [isInfinity, special, f] at inf
        · simp [isNaN, special, f] at nan
      by_cases az : coefficient a = 0
      · by_cases bz : coefficient b = 0
        · exact add_two_zeros a b bFacts nan inf az bz
        · exact add_old_zero a b bFacts nan inf az bz
      · by_cases bz : coefficient b = 0
        · exact add_count_zero a b bFacts nan inf finite az bz
        · exact add_two_nonzero a b bFacts nan inf finite az bz

end Libp2p.BehaviourPenalty.X86_64

#print axioms Libp2p.BehaviourPenalty.X86_64.faddsub_count
