import Reference.Decay
import Init.Omega

namespace Libp2p.Decay.RISCV64

theorem sign_field (x y : Word) :
    (((x ^^^ y) >>> (63 : Nat)) <<< (63 : Nat)) = if sign x != sign y then 0x8000000000000000 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases top : i = 63
  · subst i
    unfold sign
    cases hx : x.getLsbD 63 <;> cases hy : y.getLsbD 63 <;>
      simp_all only [Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, if_true, if_false] <;>
      simp_all [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, -BitVec.getLsbD_eq_getElem]
  · have small : i < 63 := by omega
    have mask : (0x8000000000000000#64).getLsbD i = false := by
      show (2^63).testBit i = false
      rw [Nat.testBit_two_pow]
      simp [Ne.symm top]
    by_cases signs : sign x = sign y <;> simp [small, signs, mask]

theorem exponent_field (x : Word) : ((x <<< (1 : Nat)) >>> (53 : Nat)).toNat = exponent x := by
  simp only [exponent, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change x.toNat * 2 % 18446744073709551616 / 9007199254740992 =
    x.toNat / 4503599627370496 % 2048
  omega

theorem fraction_field (x : Word) : ((x <<< (12 : Nat)) >>> (12 : Nat)).toNat = fraction x := by
  simp only [fraction, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change x.toNat * 4096 % 18446744073709551616 / 4096 = x.toNat % 4503599627370496
  omega

theorem magnitude_field (x : Word) : ((x <<< (1 : Nat)) >>> (1 : Nat)).toNat = magnitude x := by
  simp only [magnitude, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change x.toNat * 2 % 18446744073709551616 / 2 = x.toNat % 9223372036854775808
  omega

theorem log2_drop (coefficient shift : Nat) (kept : 0 < coefficient / 2^shift) :
    coefficient.log2 = (coefficient / 2^shift).log2 + shift := by
  have d : 0 < 2^shift := Nat.two_pow_pos _
  have quot := (Nat.log2_eq_iff (Nat.ne_of_gt kept)).mp rfl
  have left := (Nat.le_div_iff_mul_le d).mp quot.1
  have right := (Nat.div_lt_iff_lt_mul d).mp quot.2
  have pos : coefficient ≠ 0 := by
    intro h
    simp [h] at kept
  apply (Nat.log2_eq_iff pos).mpr
  constructor
  · rw [Nat.pow_add]
    exact left
  · rw [show (coefficient / 2^shift).log2 + shift + 1 =
      (coefficient / 2^shift).log2 + 1 + shift by omega, Nat.pow_add]
    exact right

def logProbe (shift : Nat) (span : Nat × Nat) : Nat × Nat :=
  let upper := span.1 >>> shift
  if upper = 0 then span else (upper, span.2 + shift)

private theorem logProbe_check (x acc step : Nat) (xpos : 0 < x)
    (small : x < 2^(step+step)) :
    let out := logProbe step (x, acc)
    0 < out.1 ∧ out.1 < 2^step ∧ out.1.log2 + out.2 = x.log2 + acc := by
  simp only [logProbe, Nat.shiftRight_eq_div_pow]
  split
  · rename_i empty
    have low : x / 2^step < 1 := by rw [empty]; decide
    have low' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos step)).mp low
    exact ⟨xpos, by simpa only [Nat.one_mul] using low', rfl⟩
  · rename_i nonzero
    have pos : 0 < x / 2^step := Nat.pos_of_ne_zero nonzero
    refine ⟨pos, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos step)).mpr (by rwa [← Nat.pow_add])
    · change (x / 2^step).log2 + (acc + step) = _
      rw [log2_drop x step pos]
      omega

/-- Six linked shifts select the highest nonzero bit of a 64-bit half. -/
theorem scanBitLength (half : Word) (acc : Nat) (nonzero : half ≠ 0) :
    let out := logProbe 1 (logProbe 2 (logProbe 4 (logProbe 8 (logProbe 16 (logProbe 32 (half.toNat, acc))))))
    out.1 = 1 ∧ out.2 = half.toNat.log2 + acc := by
  let s32 := logProbe 32 (half.toNat, acc)
  let s16 := logProbe 16 s32
  let s8 := logProbe 8 s16
  let s4 := logProbe 4 s8
  let s2 := logProbe 2 s4
  let s1 := logProbe 1 s2
  have nonzero' : 0 < half.toNat := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply nonzero
    apply BitVec.eq_of_toNat_eq
    exact eq
  have h32 : 0 < s32.1 ∧ s32.1 < 2^32 ∧ s32.1.log2 + s32.2 = half.toNat.log2 + acc :=
    logProbe_check _ _ 32 nonzero' half.isLt
  have h16 : 0 < s16.1 ∧ s16.1 < 2^16 ∧ s16.1.log2 + s16.2 = s32.1.log2 + s32.2 :=
    logProbe_check _ _ 16 h32.1 h32.2.1
  have h8 : 0 < s8.1 ∧ s8.1 < 2^8 ∧ s8.1.log2 + s8.2 = s16.1.log2 + s16.2 :=
    logProbe_check _ _ 8 h16.1 h16.2.1
  have h4 : 0 < s4.1 ∧ s4.1 < 2^4 ∧ s4.1.log2 + s4.2 = s8.1.log2 + s8.2 :=
    logProbe_check _ _ 4 h8.1 h8.2.1
  have h2 : 0 < s2.1 ∧ s2.1 < 2^2 ∧ s2.1.log2 + s2.2 = s4.1.log2 + s4.2 :=
    logProbe_check _ _ 2 h4.1 h4.2.1
  have h1 : 0 < s1.1 ∧ s1.1 < 2^1 ∧ s1.1.log2 + s1.2 = s2.1.log2 + s2.2 :=
    logProbe_check _ _ 1 h2.1 h2.2.1
  have one : s1.1 = 1 := by omega
  change s1.1 = 1 ∧ s1.2 = _
  refine ⟨one, ?_⟩
  have eq := h1.2.2.trans (h2.2.2.trans (h4.2.2.trans (h8.2.2.trans (h16.2.2.trans h32.2.2))))
  rw [one] at eq
  change 0 + s1.2 = _ at eq
  simpa only [Nat.zero_add] using eq

/-- The two discarded-bit tests used before the carry are equivalent to comparing
    the discarded remainder with the half-quantum in the reviewed reference. -/
theorem round_guard_sticky (coefficient distance : Nat) (positive : 0 < distance) :
    let quantum := 2^distance
    let half := 2^(distance - 1)
    let retained := coefficient / quantum
    let discarded := coefficient % quantum
    let guard := decide (half ≤ discarded)
    let sticky := discarded % half != 0
    (retained + (if guard && (sticky || retained % 2 == 1) then 1 else 0),
       guard || sticky) = round coefficient ((distance : Int)) := by
  let quantum := 2^distance
  let half := 2^(distance - 1)
  let retained := coefficient / quantum
  let discarded := coefficient % quantum
  have halfPos : 0 < half := Nat.two_pow_pos _
  have double : quantum = 2 * half := by
    change 2^distance = 2 * 2^(distance - 1)
    calc
      2^distance = 2^(distance - 1 + 1) := congrArg (fun n : Nat => 2^n) (by omega)
      _ = 2 * 2^(distance - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have bound : discarded < quantum := Nat.mod_lt _ (Nat.two_pow_pos _)
  have dist : ¬ (distance : Int) ≤ 0 := by omega
  have unpacked : round coefficient ((distance : Int)) =
      (retained + (if decide (quantum < 2 * discarded) ||
        (quantum == 2 * discarded && retained % 2 == 1) then 1 else 0), discarded != 0) := by
    simp only [round, if_neg dist, retained, discarded, quantum]
    rfl
  rw [unpacked]
  change (retained + (if decide (half ≤ discarded) &&
      (discarded % half != 0 || retained % 2 == 1) then 1 else 0),
      decide (half ≤ discarded) || discarded % half != 0) = _
  by_cases less : discarded < half
  · have gt : ¬ half ≤ discarded := by omega
    have belowHalf : ¬ quantum < 2 * discarded := by omega
    have unequal : ¬ quantum = 2 * discarded := by omega
    simp [gt, belowHalf, beq_eq_false_iff_ne.mpr unequal, Nat.mod_eq_of_lt less]
  · have higher : half ≤ discarded := by omega
    have nz : discarded ≠ 0 := by omega
    by_cases tie : discarded = half
    · have eq : quantum = 2 * discarded := by omega
      have remainder : discarded % half = 0 := by rw [tie, Nat.mod_self]
      simp [higher, eq, remainder, nz]
    · have bigger : quantum < 2 * discarded := by omega
      have rem : discarded % half = discarded - half := by
        rw [Nat.mod_eq_sub_mod higher, Nat.mod_eq_of_lt (by omega)]
      have remNZ : discarded - half ≠ 0 := by omega
      simp [higher, bigger, rem, remNZ, nz]

theorem coefficient_fits (a b : Word) : significand a * significand b < 2^106 := by
  have sig (w : Word) : significand w < 2^53 := by
    have f : fraction w < 2^52 := Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold significand
    split <;> omega
  have lt := Nat.mul_lt_mul_of_lt_of_le (sig a) (Nat.le_of_lt (sig b)) (by decide : 0 < 2^53)
  exact lt

/-- Nonzero binary64 coefficients never need a left shift at the binary64 output
    quantum. Two subnormals necessarily use the fixed minimum quantum. -/
theorem quantum_shift_nonnegative (a b : Word)
    (za : significand a ≠ 0) (zb : significand b ≠ 0) :
    let inputPower := power a + power b
    let top := inputPower + ((significand a * significand b).log2 : Int)
    0 ≤ max (-1074) (top - 52) - inputPower := by
  have fromNormal (x : Word) (h : exponent x ≠ 0) : 2^52 ≤ significand x := by
    unfold significand
    simp only [if_neg h]
    omega
  let coefficient := significand a * significand b
  have pos : coefficient ≠ 0 := Nat.mul_ne_zero za zb
  have logEnough (h : 2^52 ≤ coefficient) :
      0 ≤ max (-1074) (power a + power b + (coefficient.log2 : Int) - 52) - (power a + power b) := by
    have log : 52 ≤ coefficient.log2 := (Nat.le_log2 pos).mpr h
    have le : power a + power b + (coefficient.log2 : Int) - 52 ≤
        max (-1074) (power a + power b + (coefficient.log2 : Int) - 52) := Int.le_max_right ..
    omega
  by_cases ea : exponent a = 0
  · by_cases eb : exponent b = 0
    · change 0 ≤ max (-1074) (power a + power b + (coefficient.log2 : Int) - 52) - (power a + power b)
      have low : (-1074 : Int) ≤ max (-1074) (power a + power b + (coefficient.log2 : Int) - 52) :=
        Int.le_max_left ..
      have source : power a + power b = -2148 := by simp [power, ea, eb]
      omega
    · apply logEnough
      apply Nat.le_trans (fromNormal b eb)
      exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero za)
  · apply logEnough
    apply Nat.le_trans (fromNormal a ea)
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero zb)

end Libp2p.Decay.RISCV64
