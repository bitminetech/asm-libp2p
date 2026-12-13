import Init.Data.BitVec.Bitblast
import Reference.Decay

namespace Libp2p.Decay.RISCV64

structure Shifted where
  kept : Word
  guard : Bool
  sticky : Bool
  next : Bool

def exactShift (high low : Word) (distance : Nat) : Shifted :=
  let product := high ++ low
  let shifted := product <<< (128 - distance)
  ⟨(product >>> distance).setWidth 64,
    shifted.getLsbD 127, shifted <<< (1 : Nat) != 0, shifted.getLsbD 126⟩

def lowShift (high low : Word) (distance : Nat) : Shifted :=
  let r := distance
  let left := 64 - r
  let shifted := low <<< left
  ⟨(low >>> r) ||| (high <<< left), shifted.getLsbD 63,
    shifted <<< (1 : Nat) != 0, shifted.getLsbD 62⟩

def middleShift (high low : Word) : Shifted :=
  ⟨high, low.getLsbD 63, low <<< (1 : Nat) != 0, low.getLsbD 62⟩

def highShift (high low : Word) (distance : Nat) : Shifted :=
  let r := distance - 64
  let left := 64 - r
  let shifted := high <<< left
  let discarded := (shifted <<< (1 : Nat)) ||| low
  ⟨high >>> r, shifted.getLsbD 63, discarded != 0,
    if r = 1 then low.getLsbD 63 else shifted.getLsbD 62⟩

private theorem low_position (high low : Word) (distance : Nat)
    (positive : 0 < distance) (small : distance < 64) :
    (high ++ low) <<< (128 - distance) = (low <<< (64 - distance)) ++ 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_zero, valid,
    decide_true, Bool.true_and]
  have lowHalf : index - (128 - distance) < 64 := by omega
  rw [if_pos lowHalf]
  by_cases lower : index < 64
  · have above : index < 128 - distance := by omega
    simp [lower, above]
  · have top : index - 64 < 64 := by omega
    have same : index - (128 - distance) = index - 64 - (64 - distance) := by omega
    have bound : index < 128 - distance ↔ index - 64 < 64 - distance := by omega
    simp [lower, top, same, bound]

private theorem low_kept (high low : Word) (distance : Nat)
    (small : distance ≤ 64) :
    ((high ++ low) >>> distance).setWidth 64 =
      (low >>> distance) ||| (high <<< (64 - distance)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, valid, decide_true, Bool.true_and]
  by_cases lower : distance + index < 64
  · have above : index < 64 - distance := by omega
    simp [lower, above]
  · have above : ¬ index < 64 - distance := by omega
    have same : distance + index - 64 = index - (64 - distance) := by omega
    have out : low.getLsbD (distance + index) = false :=
      BitVec.getLsbD_of_ge _ _ (by omega)
    simp [lower, above, same, out]

private theorem aligned_guard (high : Word) : (high ++ 0#64).getLsbD 127 = high.getLsbD 63 := by
  rw [BitVec.getLsbD_append]
  rfl

private theorem aligned_next (high : Word) : (high ++ 0#64).getLsbD 126 = high.getLsbD 62 := by
  rw [BitVec.getLsbD_append]
  rfl

private theorem aligned_sticky (high : Word) :
    ((high ++ 0#64) <<< (1 : Nat) != 0) = (high <<< (1 : Nat) != 0) := by
  have shift : ((high ++ 0#64) <<< (1 : Nat)) = (high <<< (1 : Nat)) ++ 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro index valid
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, BitVec.getLsbD_zero, valid,
      decide_true, Bool.true_and]
    by_cases lower : index < 64
    · have left : index - 1 < 64 := by omega
      simp [lower, left]
    · have above : ¬ index < 1 := by omega
      have inside : index - 64 < 64 := by omega
      by_cases boundary : index = 64
      · subst index
        simp
      · have top : ¬ index - 1 < 64 := by omega
        have below : ¬ index - 64 < 1 := by omega
        have same : index - 1 - 64 = index - 64 - 1 := by omega
        simp [lower, above, inside, top, below, same]
  rw [shift]
  have zero : (0 : BitVec 128) = (0#64 ++ 0#64) := rfl
  by_cases eq : high <<< (1 : Nat) = 0#64
  · simp [eq]
  · have unequal : ((high <<< (1 : Nat)) ++ 0#64) ≠ (0#64 ++ 0#64) :=
      fun same => eq ((BitVec.append_left_inj _).mp same)
    change (!(high <<< (1 : Nat) ++ 0#64 == 0#64 ++ 0#64)) = (!(high <<< (1 : Nat) == 0#64))
    rw [beq_eq_false_iff_ne.mpr unequal, beq_eq_false_iff_ne.mpr eq]

theorem low_shift (high low : Word) (distance : Nat)
    (positive : 0 < distance) (small : distance < 64) :
    lowShift high low distance = exactShift high low distance := by
  simp only [lowShift, exactShift, low_position high low distance positive small,
    low_kept high low distance (Nat.le_of_lt small), aligned_guard, aligned_next, aligned_sticky]

private theorem high_kept (high low : Word) (distance : Nat)
    (large : 64 ≤ distance) :
    ((high ++ low) >>> distance).setWidth 64 = high >>> (distance - 64) := by
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, valid,
    decide_true, Bool.true_and]
  have upper : ¬ distance + index < 64 := by omega
  have same : distance + index - 64 = (distance - 64) + index := by omega
  simp [upper, same]

private theorem high_position (high low : Word) (left : Nat) (bound : left ≤ 64) :
    (high ++ low) <<< left =
      ((high <<< left) ||| (low >>> (64 - left))) ++ (low <<< left) := by
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    BitVec.getLsbD_or, valid, decide_true, Bool.true_and]
  by_cases lower : index < 64
  · have lowHalf : index - left < 64 := by omega
    simp [lower, lowHalf]
  · have inside : index - 64 < 64 := by omega
    have above : ¬ index < left := by omega
    by_cases highPart : index - left < 64
    · have lowPart : index - 64 < left := by omega
      have same : (64 - left) + (index - 64) = index - left := by omega
      simp [lower, inside, above, highPart, lowPart, same]
    · have highPartRight : ¬ index - 64 < left := by omega
      have same : index - left - 64 = index - 64 - left := by omega
      have zero : low.getLsbD ((64 - left) + (index - 64)) = false :=
        BitVec.getLsbD_of_ge _ _ (by omega)
      simp [lower, inside, above, highPart, highPartRight, same, zero]

theorem middle_shift (high low : Word) :
    middleShift high low = exactShift high low 64 := by
  simp only [middleShift, exactShift, high_kept high low 64 (Nat.le_refl _)]
  have position : (high ++ low) <<< (128 - 64) = low ++ (0#64) := by
    rw [high_position high low 64 (Nat.le_refl _)]
    have clear (w : Word) : w <<< (128 - 64) = 0 := BitVec.shiftLeft_eq_zero (by decide)
    simp [clear]
  rw [position, aligned_guard, aligned_sticky, aligned_next]
  rfl

private theorem split_zero (word : Word) (left : Nat) (bound : left ≤ 64) :
    word >>> (64 - left) = 0#64 ∧ word <<< left = 0#64 ↔ word = 0#64 := by
  refine ⟨?_, fun eq => by simp [eq]⟩
  rintro ⟨upper, lower⟩
  apply BitVec.eq_of_getLsbD_eq
  intro index valid
  by_cases lo : index < 64 - left
  · have eq := congrArg (fun b : Word => b.getLsbD (index + left)) lower
    have inRange : index + left < 64 := by omega
    have notBelow : ¬ index + left < left := by omega
    simpa only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, inRange, decide_true,
      Bool.true_and, notBelow, decide_false, Bool.not_false, Nat.add_sub_cancel] using eq
  · have eq := congrArg (fun b : Word => b.getLsbD (index - (64 - left))) upper
    have same : 64 - left + (index - (64 - left)) = index := by omega
    simpa only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, same] using eq

private theorem high_sticky (high low : Word) (left : Nat) (bound : left + 1 ≤ 64) :
    (((high ++ low) <<< left) <<< (1 : Nat) != 0) =
      ((((high <<< left) <<< (1 : Nat)) ||| low) != 0) := by
  rw [← BitVec.shiftLeft_add, ← BitVec.shiftLeft_add,
    high_position high low (left + 1) bound]
  have both : 0#128 = (0#64 ++ 0#64) := rfl
  have eqIff : ((high <<< (left + 1) ||| low >>> (64 - (left + 1))) ++
      (low <<< (left + 1))) = 0#128 ↔ (high <<< (left + 1) ||| low) = 0#64 := by
    have halves (hi lo : Word) : hi ++ lo = 0#128 ↔ hi = 0#64 ∧ lo = 0#64 := by
      refine ⟨fun h => ⟨?_, ?_⟩, ?_⟩
      · rw [both] at h
        simpa only [BitVec.extractLsb'_append_eq_left] using
          congrArg (fun bits : BitVec 128 => bits.extractLsb' 64 64) h
      · rw [both] at h
        simpa only [BitVec.extractLsb'_append_eq_right] using
          congrArg (fun bits : BitVec 128 => bits.extractLsb' 0 64) h
      · rintro ⟨rfl, rfl⟩
        rfl
    rw [halves, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, and_assoc, split_zero low _ bound]
  by_cases zero : (high <<< (left + 1) ||| low) = 0#64
  · have full := eqIff.mpr zero
    rw [full, zero]
    rfl
  · have full := fun h => zero (eqIff.mp h)
    change (!(_ == 0#128)) = (!(_ == 0#64))
    simp only [beq_eq_false_iff_ne.mpr full, beq_eq_false_iff_ne.mpr zero]

theorem high_shift (high low : Word) (distance : Nat)
    (large : 64 < distance) (bound : distance < 128) :
    highShift high low distance = exactShift high low distance := by
  have same : 64 - (distance - 64) = 128 - distance := by omega
  have leftBound : (128 - distance) + 1 ≤ 64 := by omega
  have guard : ((high ++ low) <<< (128 - distance)).getLsbD 127 =
      (high <<< (128 - distance)).getLsbD 63 := by
    have below : ¬ 127 < 128 - distance := by omega
    have within : ¬ 127 - (128 - distance) < 64 := by omega
    have small : ¬ 63 < 128 - distance := by omega
    have index : 127 - (128 - distance) - 64 = 63 - (128 - distance) := by omega
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, below, within, small, index,
      decide_false, Bool.not_false, if_false] <;> rfl
  have next : ((high ++ low) <<< (128 - distance)).getLsbD 126 =
      (if distance - 64 = 1 then low.getLsbD 63 else
        (high <<< (128 - distance)).getLsbD 62) := by
    have below : ¬ 126 < 128 - distance := by omega
    by_cases edge : distance - 64 = 1
    · have index : 126 - (128 - distance) = 63 := by omega
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, below, edge, index,
        decide_false, Bool.not_false, if_true] <;> rfl
    · have within : ¬ 126 - (128 - distance) < 64 := by omega
      have small : ¬ 62 < 128 - distance := by omega
      have index : 126 - (128 - distance) - 64 = 62 - (128 - distance) := by omega
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, below, edge, within, small, index,
        decide_false, Bool.not_false, if_false] <;> rfl
  simp only [highShift, exactShift, high_kept high low distance (Nat.le_of_lt large),
    same, guard, next, high_sticky high low _ leftBound]

theorem kept_value (high low : Word) (distance : Nat) :
    (exactShift high low distance).kept.toNat =
      ((high.toNat * 2^64 + low.toNat) / 2^distance) % 2^64 := by
  rw [exactShift]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

end Libp2p.Decay.RISCV64
