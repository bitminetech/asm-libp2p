import Proofs.ScoreMeshLeaveRISCV64Align
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def effective (x : Word) : Nat := if exponent x = 0 then 1 else exponent x
def significand (x : Word) : Nat := if exponent x = 0 then fraction x else 2^52 + fraction x

theorem units_effective (x : Word) : units x = significand x * 2^(effective x-1) := by
  unfold units significand effective
  split <;> simp_all

theorem sig_bound (x : Word) : significand x < 2^53 := by
  have h : fraction x < 2^52 := Nat.mod_lt _ (by decide)
  unfold significand
  split <;> omega

theorem read_sig (x : Word) :
    (if counterExponent x = 0 then (counterMagnitude x <<< (12 : Nat)) >>> (12 : Nat)
      else ((counterMagnitude x <<< (12 : Nat)) >>> (12 : Nat)) ||| (1#64 <<< (52 : Nat))).toNat =
      significand x := by
  have zero : counterExponent x = 0 ↔ exponent x = 0 := by
    rw [← BitVec.toNat_inj, exponent_word]
    rfl
  by_cases sub : exponent x = 0
  · rw [if_pos (zero.mpr sub), fraction_word]
    exact (if_pos sub).symm
  · rw [if_neg (fun ez => sub (zero.mp ez)), BitVec.toNat_or, fraction_word]
    change fraction x ||| 2^52 = significand x
    have h : fraction x < 2^52 := Nat.mod_lt _ (by decide)
    have bits : 2^52 ||| fraction x = 2^52 + fraction x := (Nat.two_pow_add_eq_or_of_lt h 1).symm
    rw [Nat.or_comm, bits]
    exact (if_neg sub).symm

theorem effective_word (x : Word) :
    (if counterExponent x = 0 then 1 else counterExponent x).toNat = effective x := by
  have zero : counterExponent x = 0 ↔ exponent x = 0 := by
    rw [← BitVec.toNat_inj, exponent_word]
    rfl
  by_cases h : exponent x = 0
  · rw [if_pos (zero.mpr h)]
    exact (if_pos h).symm
  · rw [if_neg (fun hz => h (zero.mp hz)), exponent_word]
    exact (if_neg h).symm

theorem sign_word (x : Word) : x >>> (63 : Nat) = if sign x then 1#64 else 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have bound := x.isLt
  unfold sign
  rw [BitVec.getLsbD_eq_getElem (by decide), BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
  · change x.toNat / 2^63 = 1
    omega
  · change x.toNat / 2^63 = 0
    omega


def key (x : Word) := x <<< (1 : Nat)

theorem key_nat (x : Word) : (key x).toNat = x.toNat % 2^63 * 2 := by
  rw [key, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mul_mod_mul_right 2 x.toNat (2^63)

theorem order {x y : Word} (ord : key y ≤ key x) :
    exponent y ≤ exponent x ∧ effective y ≤ effective x ∧
    (effective x = effective y → significand y ≤ significand x) := by
  rw [BitVec.le_def, key_nat, key_nat] at ord
  unfold effective significand exponent fraction
  split <;> split <;> omega

theorem wide (x : Word) (h : 1 < effective x) : 2^52 ≤ significand x := by
  unfold effective at h
  unfold significand
  split <;> split at h <;> omega

theorem eff_pos (x : Word) : 0 < effective x := by
  unfold effective
  split <;> omega

def aligned (x y : Word) := stickyRight (significand y * 8) (effective x - effective y)

theorem aligned_order {x y : Word} (ord : key y ≤ key x) :
    aligned x y ≤ significand x * 8 ∧
    (aligned x y = significand x * 8 ↔ units y = units x) ∧ units y ≤ units x := by
  obtain ⟨_,le,same⟩ := order ord
  rw [units_effective,units_effective]
  unfold aligned
  by_cases eq : effective x = effective y
  · have sm := same eq
    rw [eq,Nat.sub_self]
    have h := Nat.two_pow_pos (effective y - 1)
    simp only [stickyRight, Nat.pow_zero, Nat.mod_one, if_true, Nat.div_one]
    have cancel : significand y * 2^(effective y-1) = significand x * 2^(effective y-1) ↔ significand y = significand x := ⟨Nat.eq_of_mul_eq_mul_right h,fun t => by rw [t]⟩
    refine ⟨?_,?_,Nat.mul_le_mul_right _ sm⟩
    · omega
    · rw [cancel]; omega
  have pos := eff_pos y
  have wx := wide x (by omega)
  have sy := sig_bound y
  have st := sticky_padded_small _ _ sy (show 0 < effective x - effective y by omega)
  have sub : significand y * 2^(effective y-1) < significand x * 2^(effective x-1) := by
    calc
      _ < 2^53 * 2^(effective y-1) := Nat.mul_lt_mul_of_pos_right sy (Nat.two_pow_pos _)
      _ = 2^52 * 2^(effective y-1+1) := by rw [← Nat.pow_add, ← Nat.pow_add, show 53 + (effective y-1) = 52+(effective y-1+1) by omega]
      _ ≤ _ := Nat.mul_le_mul wx (Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem signs (a b : Nat) (ha hb : Bool) (ord : b ≤ a) :
    let z := (if ha then -(Int.ofNat a) else Int.ofNat a) +
             (if hb then -(Int.ofNat b) else Int.ofNat b)
    (decide (z < 0) || (z == 0 && ha && hb)) = (ha && (ha == hb || a != b)) ∧
    z.natAbs = magnitude (ha != hb) a b := by
  cases ha <;> cases hb <;> simp [magnitude] <;> try omega
  constructor
  · apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,bne_iff_ne]; omega
  · omega

def amount (x y : Word) := magnitude (sign x != sign y) (significand x * 8) (aligned x y)

theorem finite {x y : Word} (ord : key y ≤ key x) (fin : exponent x ≠ 2047) :
    let neg := sign x && (sign x == sign y || amount x y != 0)
    ∃ u, Represents (amount x y) (effective x - 1) u ∧
      Binary64.rvAdd x y = roundUnits neg u := by
  obtain ⟨ey,le,_⟩ := order ord
  have bound : exponent x < 2048 := Nat.mod_lt _ (by decide)
  have fy : exponent y ≠ 2047 := by omega
  obtain ⟨_,eq,ordU⟩ := aligned_order ord
  have sg := signs _ _ (sign x) (sign y) ordU
  have correction : (sign x == sign y || units x != units y) =
      (sign x == sign y || amount x y != 0) := by
    by_cases h : sign x = sign y
    · simp [h]
    · simp only [amount,magnitude, bne_iff_ne.mpr h, if_true, beq_eq_false_iff_ne.mpr h, Bool.false_or]
      have less := (aligned_order ord).1
      apply Bool.eq_iff_iff.mpr
      rw [bne_iff_ne,bne_iff_ne]
      omega
  obtain ⟨u,rep,matchSum⟩ := scaled (sign x && (sign x == sign y || amount x y != 0)) (sign x != sign y) (significand x) (significand y) (effective x) (effective y) le (eff_pos y) (wide x) (sig_bound y)
  refine ⟨u,rep,?_⟩
  simp only [Binary64.rvAdd, isNaN, isInfinity, beq_eq_false_iff_ne.mpr fin,
    beq_eq_false_iff_ne.mpr fy, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false,
    signedUnits]
  obtain ⟨sx,sy⟩ := sg
  refine (congr (congrArg roundUnits sx) sy).trans ?_
  rw [correction]
  rw [units_effective,units_effective]
  exact matchSum

end Libp2p.ScoreMeshLeave.RISCV64.Sum
