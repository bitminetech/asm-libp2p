import Proofs.BehaviourPenaltyRISCV64Arithmetic
import Proofs.BehaviourPenaltyRISCV64AlignmentMath
import Proofs.BehaviourPenaltyRISCV64SumNormalize

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D

private theorem carry_nat (w : Word) : (carryWord w).toNat = stickyRight w.toNat 1 := by
  unfold carryWord stickyRight
  dsimp only
  rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_and]
  change w.toNat / 2 ||| (w.toNat &&& 1) =
    if w.toNat % 2 = 0 then w.toNat / 2 else w.toNat / 2 ||| 1
  rw [Nat.and_one_is_mod]
  split
  · rename_i h
    rw [h, Nat.or_zero]
  · rename_i h
    rw [show w.toNat % 2 = 1 by omega]

private theorem sticky_half_range (n : Nat) (lower : 2^56 ≤ n) (upper : n < 2^57) :
    2^55 ≤ stickyRight n 1 ∧ stickyRight n 1 < 2^56 := by
  unfold stickyRight
  dsimp only
  split
  · omega
  · rw [sticky_bit]
    omega

private theorem carry_iff (w : Word) : w >>> (56 : Nat) ≠ 0 ↔ 2^56 ≤ w.toNat := by
  rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ¬ w.toNat / 2^56 = 0 ↔ 2^56 ≤ w.toNat
  omega

private theorem complete_round (s : ScalarState) (neg : Bool) (scale : Nat)
    (sgn : s.read (.Regidx 28) = if neg then 1#64 else 0)
    (sexp : (s.read (.Regidx 15)).toNat = scale + 4)
    (lower : 2^55 ≤ (s.read (.Regidx 6)).toNat)
    (upper : (s.read (.Regidx 6)).toNat < 2^56)
    (finite : (roundUnits neg ((s.read (.Regidx 6)).toNat * 2^scale)).2.overflow = false) :
    let ref := roundUnits neg ((s.read (.Regidx 6)).toNat * 2^scale)
    ∃ out path, runUntil 332 13 290 s = some (path,out) ∧
      out.read (.Regidx 13) = ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) := by
  obtain ⟨out, execution, bits, flags⟩ := round_leaf s 0
  obtain ⟨hv,hf⟩ := finish_reference s neg scale sgn sexp lower upper finite
  exact ⟨out, _, execution, bits.trans hv, flags.trans hf⟩

theorem rounded_add_path (s : ScalarState) (exp : Nat)
    (add : s.read (.Regidx 7) = 0) (pos : s.read (.Regidx 28) = 0)
    (ex : (s.read (.Regidx 15)).toNat = exp) (lo : 4 ≤ exp) (hi : exp ≤ 2047)
    (low : 2^55 ≤ (s.read (.Regidx 6)).toNat + (s.read (.Regidx 17)).toNat)
    (high : (s.read (.Regidx 6)).toNat + (s.read (.Regidx 17)).toNat < 2^57)
    (finite : (roundUnits false (((s.read (.Regidx 6)).toNat + (s.read (.Regidx 17)).toNat) * 2^(exp-4))).2.overflow = false) :
    let ref := roundUnits false (((s.read (.Regidx 6)).toNat + (s.read (.Regidx 17)).toNat) * 2^(exp-4))
    ∃ out path, runUntil 332 22 234 s = some (path,out) ∧
      out.read (.Regidx 13) = ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) := by
  dsimp only
  let n := s.read (.Regidx 6) + s.read (.Regidx 17)
  have nvalue : n.toNat = (s.read (.Regidx 6)).toNat + (s.read (.Regidx 17)).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  rw [← nvalue] at low high finite ⊢
  obtain ⟨stage, prefixPath, execution, safe, word, exponentValue, signValue, flagValue⟩ := add_path s 0 add
  change stage.read (.Regidx 6) = (if n >>> (56 : Nat) ≠ 0 then carryWord n else n) at word
  change stage.read (.Regidx 15) = (if n >>> (56 : Nat) ≠ 0 then s.read (.Regidx 15) + 1 else s.read (.Regidx 15)) at exponentValue
  have sgn := signValue.trans pos
  by_cases carry : n >>> (56 : Nat) ≠ 0
  · rw [if_pos carry] at word exponentValue
    have hcarry := (carry_iff n).mp carry
    have wn := (congrArg BitVec.toNat word).trans (carry_nat n)
    have eb : (stage.read (.Regidx 15)).toNat = exp-4+1+4 := by
      rw [exponentValue, BitVec.toNat_add, ex]
      change (exp+1) % 2^64 = _
      omega
    obtain ⟨lower,upper⟩ := sticky_half_range n.toNat hcarry high
    have eq := rounded_carry false n.toNat (exp-4) hcarry
    rw [← wn] at eq
    rw [eq] at finite ⊢
    obtain ⟨out, tail, run, bits, flags⟩ := complete_round stage false (exp-4+1) sgn eb
      (wn ▸ lower) (wn ▸ upper) finite
    exact ⟨out, prefixPath ++ tail, runUntil_compose execution run safe, bits, by rw [flags, flagValue]⟩
  · rw [if_neg carry] at word exponentValue
    have wn := congrArg BitVec.toNat word
    have upper : n.toNat < 2^56 := Nat.lt_of_not_ge (fun h => carry ((carry_iff n).mpr h))
    have eb : (stage.read (.Regidx 15)).toNat = exp-4+4 := by rw [exponentValue, ex]; omega
    rw [← wn] at finite ⊢
    obtain ⟨out, tail, run, bits, flags⟩ := complete_round stage false (exp-4) sgn eb
      (wn ▸ low) (wn ▸ upper) finite
    exact ⟨out, prefixPath ++ tail, runUntil_compose execution run safe, bits, by rw [flags, flagValue]⟩

private theorem sumTrace_before_tail (n : Nat) : 332 ∉ sumTrace n := by
  induction n with
  | zero => decide
  | succ n ih => simpa [sumTrace] using ih

theorem rounded_subtract_path (s : ScalarState) (exp : Nat) (negative : Bool)
    (sub : s.read (.Regidx 7) ≠ 0)
    (signValue : s.read (.Regidx 28) = if negative then 1#64 else 0)
    (ex : (s.read (.Regidx 15)).toNat = exp) (lo : 59 ≤ exp)
    (ordered : (s.read (.Regidx 17)).toNat ≤ (s.read (.Regidx 6)).toNat)
    (high : (s.read (.Regidx 6)).toNat < 2^56)
    (finite : (roundUnits negative (((s.read (.Regidx 6)).toNat - (s.read (.Regidx 17)).toNat) * 2^(exp-4))).2.overflow = false) :
    let raw := (s.read (.Regidx 6)).toNat - (s.read (.Regidx 17)).toNat
    let ref := roundUnits (negative && raw != 0) (raw * 2^(exp-4))
    ∃ fuel out path, fuel ≤ 295 ∧ runUntil 332 fuel 234 s = some (path,out) ∧
      out.read (.Regidx 13) = ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) := by
  dsimp only
  let n := s.read (.Regidx 6) - s.read (.Regidx 17)
  have nv : n.toNat = (s.read (.Regidx 6)).toNat - (s.read (.Regidx 17)).toNat := BitVec.toNat_sub_of_le ordered
  rw [← nv] at finite ⊢
  obtain ⟨stage, prefixPath, exec, safe, read, ep, sg, flag, zero⟩ := subtract_path s 0 sub
  change (stage.read (.Regidx 6)) = n at read
  by_cases h : n = 0
  · have raw : n.toNat = 0 := congrArg BitVec.toNat h
    have rz : roundUnits (negative && n.toNat != 0) (n.toNat * 2^(exp-4)) = (0, {}) := by
      rw [raw, Nat.zero_mul]
      cases negative <;> rfl
    rw [rz]
    refine ⟨5, stage, prefixPath, by decide, ?_, zero h, ?_⟩
    · rw [if_pos h] at exec
      exact exec
    · exact flag.trans (BitVec.or_zero).symm
  · have nz : n.toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
    have sameSign : (negative && n.toNat != 0) = negative := by
      rw [bne_iff_ne.mpr nz, Bool.and_true]
    rw [sameSign]
    have bound : n.toNat < 2^56 := by omega
    rw [if_neg h] at exec
    let d := 55-n.toNat.log2
    have boundStage : (stage.read (.Regidx 6)).toNat < 2^56 := by rw [read]; exact bound
    have nzStage : (stage.read (.Regidx 6)).toNat ≠ 0 := by rw [read]; exact nz
    obtain ⟨endStage, path2, sig, ex2, keep, _⟩ := sum_normalize stage nzStage boundStage 0
    rw [read] at path2 sig ex2
    obtain ⟨lower, upper, fits⟩ := normalize_guard n.toNat nz bound
    have expWord : (endStage.read (.Regidx 15)).toNat = exp-4-d+4 := by
      rw [ex2, BitVec.toNat_sub_of_le (by
        change (BitVec.ofNat 64 d).toNat ≤ (stage.read (.Regidx 15)).toNat
        rw [BitVec.toNat_ofNat, ep, ex]
        omega), BitVec.toNat_ofNat, ep, ex]
      change exp - d % 2^64 = _
      omega
    have unitsEq : (endStage.read (.Regidx 6)).toNat * 2^(exp-4-d) = n.toNat * 2^(exp-4) := by
      rw [sig]
      exact normalize_units n.toNat d (exp-4) (by omega)
    have fs : (roundUnits negative ((endStage.read (.Regidx 6)).toNat * 2^(exp-4-d))).2.overflow = false :=
      (congrArg (fun k => (roundUnits negative k).2.overflow) unitsEq).trans finite
    have signEnd := (keep (.Regidx 28) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans (sg.trans signValue)
    obtain ⟨out, path3, edge, bits, flags⟩ := complete_round endStage negative (exp-4-d) signEnd expWord
      (sig ▸ lower) (sig ▸ upper) fs
    have endFlags := (keep (.Regidx 12) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)).trans flag
    refine ⟨_, out, _, ?_, runUntil_compose exec (runUntil_compose path2 edge (sumTrace_before_tail d)) safe, ?_, ?_⟩
    · omega
    · rw [bits, unitsEq]
    · rw [flags, endFlags, unitsEq]

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.rounded_add_path
#print axioms Libp2p.BehaviourPenalty.RISCV64.rounded_subtract_path
