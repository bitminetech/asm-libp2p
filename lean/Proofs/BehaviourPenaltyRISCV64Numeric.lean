import Proofs.BehaviourPenaltyRISCV64Entry
import Proofs.BehaviourPenaltyRISCV64CountPath
import Proofs.BehaviourPenaltyRISCV64FiniteReference

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D

set_option maxRecDepth 100000
set_option exponentiation.threshold 2100

def invalidWord (invalid : Bool) : Word := if invalid then 16 else 0
def inexactWord (inexact : Bool) : Word := if inexact then 1 else 0

private theorem full_exp (old : Word) : counterExponent old = 2047 ↔ exponent old = 2047 := by
  rw [← BitVec.toNat_inj, exponent_word]
  rfl

private theorem special_reference (old inc : Word) (h : exponent old = 2047) :
    addCount .riscv64 old inc = (specialValue old, {invalid := isSignaling old}) ∧
      specialFlags old = invalidWord (isSignaling old) := by
  have top := fractionTop_zero old
  have quiet := fractionTop_quiet old
  by_cases empty : fraction old = 0
  · have raw := top.mpr empty
    simp [addCount, isNaN, isInfinity, isSignaling, h, empty, specialValue, specialFlags, raw, invalidWord]
  · have live : fractionTop old ≠ 0 := fun hz => empty (top.mp hz)
    have quiet64 : fractionTop old >>> (63 : Nat) = 0#64 ↔ fraction old < 2^51 := quiet
    have live64 : fractionTop old ≠ 0#64 := live
    simp [addCount, isNaN, isSignaling, h, empty, specialValue, specialFlags, live64, quiet64, invalidWord]

private theorem exponent_lt (x : Word) : exponent x < 2048 := Nat.mod_lt _ (by decide)

private theorem default_zero_count : roundedCount 0 = (0,{}) := by
  unfold roundedCount
  rw [show (0 : Word).toNat = 0 from rfl, Nat.zero_mul, roundUnits_exact_subnormal (by decide)]
  rfl

private theorem magnitude_zero (old : Word) :
    counterMagnitude old = 0 ↔ units old = 0 := by
  have nonzero : 2^(exponent old - 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  unfold units
  rw [← BitVec.toNat_inj, magnitude_nat]
  rw [Nat.mul_eq_zero, or_iff_left nonzero]
  unfold exponent fraction
  change old.toNat % 2^63 = 0 ↔
    (if old.toNat / 2^52 % 2048 = 0 then old.toNat % 2^52 else 2^52 + old.toNat % 2^52) = 0
  have divmod := Nat.mod_add_div (old.toNat % 2^63) (2^52)
  have hquot : (old.toNat % 2^63) / 2^52 = old.toNat / 2^52 % 2048 :=
    Nat.mod_mul_right_div_self old.toNat (2^52) 2048
  rw [hquot, Nat.mod_mod_of_dvd _ (by decide : 2^52 ∣ 2^63)] at divmod
  split <;> omega

private theorem finite_zero_count (old : Word) (h : exponent old < 2047) :
    addCount .riscv64 old (0:Word) = (if counterMagnitude old = 0 then 0 else old, {}) := by
  have test : (exponent old == 2047) = false := by apply beq_eq_false_iff_ne.mpr; omega
  unfold addCount
  simp only [isNaN, isInfinity, test, Bool.false_and, Bool.false_eq_true, if_false]
  have uz : units (0:Word) = 0 := rfl
  rw [uz, show Int.ofNat 0 = 0 from rfl, Int.add_zero]
  by_cases eq : counterMagnitude old = 0
  · have u := (magnitude_zero old).mp eq
    have s : signedUnits old = 0 := by unfold signedUnits; rw [u]; split <;> rfl
    rw [if_pos eq, s]
    rfl
  · have u : units old ≠ 0 := fun hz => eq ((magnitude_zero old).mpr hz)
    have abs : (signedUnits old).natAbs = units old := by unfold signedUnits; split <;> simp
    have signEq : decide (signedUnits old < 0) = sign old := by
      unfold signedUnits
      cases sign old <;> simp <;> omega
    rw [if_neg eq, abs, signEq, roundUnits_original old h]

def outcome (old count : Word) (out : ScalarState) : Prop :=
  let ref := update .riscv64 old count
  out.read (.Regidx 13) = ref.1 ∧
    out.read (.Regidx 12) = invalidWord ref.2.invalid ||| inexactWord ref.2.inexact ∧
    ref.2.overflow = false ∧ ref.2.underflow = false ∧ ref.2.denormalOperand = false

private def finishResult (conv addition : Word × Exceptions) : Word × Exceptions :=
  (addition.1, {
    addition.2 with inexact := addition.2.inexact || conv.2.inexact, denormalOperand := false })

private theorem finish_is_update (old count : Word) :
    update .riscv64 old count =
      finishResult (roundedCount count) (addCount .riscv64 old (roundedCount count).1) := rfl

private theorem special_outcome_of (old count : Word) (out : ScalarState) (cv : Word × Exceptions)
    (special : exponent old = 2047)
    (combined : update .riscv64 old count = finishResult cv (addCount .riscv64 old cv.1))
    (word : out.read (.Regidx 13) = specialValue old)
    (flags : out.read (.Regidx 12) = specialFlags old ||| inexactWord cv.2.inexact) :
    outcome old count out := by
  obtain ⟨sp, fl⟩ := special_reference old cv.1 special
  have summary : update .riscv64 old count = finishResult cv (specialValue old, {invalid := isSignaling old}) :=
    combined.trans (congrArg (finishResult cv) sp)
  unfold outcome
  rw [summary]
  dsimp only [finishResult]
  rw [Bool.false_or]
  exact ⟨word, flags.trans (congrArg (· ||| inexactWord cv.2.inexact) fl), rfl, rfl, rfl⟩

private theorem special_outcome (old count : Word) (out : ScalarState)
    (special : exponent old = 2047)
    (word : out.read (.Regidx 13) = specialValue old)
    (flags : out.read (.Regidx 12) = specialFlags old ||| inexactWord (roundedCount count).2.inexact) :
    outcome old count out :=
  special_outcome_of old count out (roundedCount count) special (finish_is_update old count) word flags

private theorem zero_outcome (old : Word) (out : ScalarState)
    (finite : exponent old < 2047)
    (word : out.read (.Regidx 13) = if counterMagnitude old = 0 then 0 else old)
    (flags : out.read (.Regidx 12) = 0) :
    outcome old 0 out := by
  have r : update .riscv64 old 0 = (if counterMagnitude old = 0 then 0 else old, {}) := by
    unfold update
    rw [default_zero_count]
    dsimp only
    rw [finite_zero_count old finite]
    rfl
  unfold outcome
  rw [r]
  have zflags : invalidWord false ||| inexactWord false = 0 := by decide +kernel
  exact ⟨word, flags.trans zflags.symm, rfl, rfl, rfl⟩

private theorem finished_outcome (old count : Word) (out : ScalarState) (cv sum : Word × Exceptions)
    (ref : update .riscv64 old count = finishResult cv sum)
    (word : out.read (.Regidx 13) = sum.1)
    (raised : out.read (.Regidx 12) =
      (0 ||| inexactWord cv.2.inexact) ||| inexactWord sum.2.inexact)
    (invalid : sum.2.invalid = false) (overflow : sum.2.overflow = false) :
    outcome old count out := by
  have under := update_no_underflow .riscv64 old count
  rw [ref] at under
  unfold outcome
  rw [ref]
  refine ⟨word, ?_, overflow, under, rfl⟩
  change _ = invalidWord sum.2.invalid ||| inexactWord (sum.2.inexact || cv.2.inexact)
  rw [raised, invalid]
  cases cv.2.inexact <;> cases sum.2.inexact <;> decide

private theorem run_special_zero {s stage : ScalarState} {old count : Word} {trace : List Nat}
    (execution : runUntil 332 17 4 s = some (trace,stage))
    (v : stage.read (.Regidx 13) = specialValue old) (f : stage.read (.Regidx 12) = specialFlags old)
    (z : count = 0) (special : exponent old = 2047) :
    ∃ fuel out path, fuel ≤ 611 ∧ runUntil 332 fuel 4 s = some (path,out) ∧ outcome old count out := by
  have ix : (roundedCount count).2.inexact = false := by rw [z, default_zero_count]
  have flags : stage.read (.Regidx 12) = specialFlags old ||| inexactWord (roundedCount count).2.inexact := by
    rw [f, ix]
    exact BitVec.or_zero.symm
  exact ⟨17, stage, trace, by decide, execution, special_outcome old count stage special v flags⟩

private theorem run_special_live {s stage : ScalarState} {old count : Word} {trace : List Nat}
    (execution : runUntil 74 17 4 s = some (trace,stage)) (safe : 332 ∉ trace)
    (v : stage.read (.Regidx 13) = specialValue old) (f : stage.read (.Regidx 12) = specialFlags old)
    (arg : stage.read (.Regidx 11) = count) (preset : stage.read (.Regidx 16) = 1086)
    (sel : stage.read (.Regidx 31) = 1) (nz : count ≠ 0) (special : exponent old = 2047) :
    ∃ fuel out path, fuel ≤ 611 ∧ runUntil 332 fuel 4 s = some (path,out) ∧ outcome old count out := by
  have n : count.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  obtain ⟨fuel, mid, secondPath, countBound, run, safe2, _, _, _, _, fs, v13, _, _, v31⟩ :=
    count_path stage count n arg preset
  have stop := finish_special_path mid 0 (by rw [v31,sel]; decide)
  have flags : mid.read (.Regidx 12) = specialFlags old ||| inexactWord (roundedCount count).2.inexact :=
    fs.trans (congrArg (· ||| inexactWord (roundedCount count).2.inexact) f)
  exact ⟨17+(fuel+1), mid, _, by omega, runUntil_compose execution (runUntil_compose run stop safe2) safe,
    special_outcome old count mid special (v13.trans v) flags⟩

private theorem run_ordinary_live {s stage : ScalarState} {old count : Word} {trace : List Nat}
    (execution : runUntil 74 17 4 s = some (trace,stage)) (safe : 332 ∉ trace)
    (v : stage.read (.Regidx 13) = old) (f : stage.read (.Regidx 12) = 0)
    (arg : stage.read (.Regidx 11) = count) (preset : stage.read (.Regidx 16) = 1086)
    (sel : stage.read (.Regidx 31) = 0) (nz : count ≠ 0) (normal : exponent old < 2047)
    (mag : stage.read (.Regidx 14) = counterMagnitude old) (exp : stage.read (.Regidx 15) = counterExponent old) :
    ∃ fuel out path, fuel ≤ 611 ∧ runUntil 332 fuel 4 s = some (path,out) ∧ outcome old count out := by
  have n : count.toNat ≠ 0 := fun h => nz (BitVec.eq_of_toNat_eq h)
  obtain ⟨fuel, mid, secondPath, countBound, run, safe2, low, high, ee, mm, fs, v13, v14, v15, v31⟩ :=
    count_path stage count n arg preset
  have u := finish_is_update old count
  generalize hcv : roundedCount count = cv at low high ee mm fs u
  obtain ⟨tailFuel, final, tail, tailBound, lastRun, bits, actualFlags, invalid, overflow⟩ :=
    finite_reference_path mid old cv.1 (v13.trans v) (v14.trans mag) (v15.trans exp) ee mm normal low high (v31.trans sel)
  let sum := addCount .riscv64 old cv.1
  have fs' : mid.read (.Regidx 12) = 0 ||| inexactWord cv.2.inexact :=
    fs.trans (congrArg (· ||| inexactWord cv.2.inexact) f)
  have flags : final.read (.Regidx 12) = (0 ||| inexactWord cv.2.inexact) ||| inexactWord sum.2.inexact :=
    actualFlags.trans (congrArg (· ||| inexactWord sum.2.inexact) fs')
  exact ⟨17+(fuel+tailFuel), final, _, by omega, runUntil_compose execution (runUntil_compose run lastRun safe2) safe,
    finished_outcome old count final cv sum u bits flags invalid overflow⟩

theorem numeric_path (s : ScalarState) :
    let old := s.read (.Regidx 13)
    let count := s.read (.Regidx 11)
    ∃ fuel out path, fuel ≤ 611 ∧ runUntil 332 fuel 4 s = some (path,out) ∧ outcome old count out := by
  dsimp only
  let old := s.read (.Regidx 13)
  let count := s.read (.Regidx 11)
  obtain ⟨stage, firstPath, execution, safe, value, flags, countArg, mag, exp, preset⟩ := entry_path s 0
  change runUntil (if count = 0 then 332 else 74) (0+17) 4 s = some (firstPath,stage) at execution
  change stage.read (.Regidx 13) = (if counterExponent old = 2047 then specialValue old
    else if count = 0 ∧ counterMagnitude old = 0 then 0 else old) at value
  change stage.read (.Regidx 12) = (if counterExponent old = 2047 then specialFlags old else 0) at flags
  by_cases special : counterExponent old = 2047
  · have all := (full_exp old).mp special
    rw [if_pos special] at value flags
    by_cases zero : count = 0
    · rw [if_pos zero] at execution
      exact run_special_zero execution value flags zero all
    · rw [if_neg zero] at execution
      obtain ⟨p16,p31⟩ := preset zero
      exact run_special_live execution safe value flags countArg p16 (p31.trans (if_pos special)) zero all
  · have finite : exponent old < 2047 := by
      have h : exponent old < 2048 := exponent_lt old
      have ne : exponent old ≠ 2047 := fun he => special ((full_exp old).mpr he)
      omega
    rw [if_neg special] at value flags
    by_cases zero : count = 0
    · rw [if_pos zero] at execution
      have result : stage.read (.Regidx 13) = if counterMagnitude old = 0 then 0 else old := by
        by_cases m : counterMagnitude old = 0
        · exact value.trans ((if_pos ⟨zero,m⟩).trans (if_pos m).symm)
        · exact value.trans ((if_neg (fun h => m h.2)).trans (if_neg m).symm)
      have h : outcome old count stage := by
        rw [zero]
        exact zero_outcome old stage finite result flags
      exact ⟨17, stage, firstPath, by decide, execution, h⟩
    · rw [if_neg zero] at execution
      obtain ⟨p16,p31⟩ := preset zero
      have bits := value.trans (if_neg (fun h => zero h.1))
      exact run_ordinary_live execution safe bits flags countArg p16 (p31.trans (if_neg special)) zero finite mag exp

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.numeric_path
