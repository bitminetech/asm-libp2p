import Proofs.BehaviourPenaltyRISCV64AlignPath
import Proofs.BehaviourPenaltyRISCV64RoundedPath

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D

private theorem sticky_zero_shift (n : Nat) : stickyRight n 0 = n := by
  simp [stickyRight, Nat.mod_one]

private theorem aligned_sign (hi lo major minor : Nat) (negative subtract : Bool)
    (ord : lo ≤ hi) (pos : 0 < lo) (large : 2^52 ≤ major) (small : minor < 2^53) :
    let exact := magnitude subtract (major * 2^(hi-1)) (minor * 2^(lo-1))
    let approx := magnitude subtract (major * 8) (stickyRight (minor*8) (hi-lo))
    (negative && (exact != 0)) = (negative && (approx != 0)) := by
  dsimp only
  have zeroIff : magnitude subtract (major * 2^(hi-1)) (minor * 2^(lo-1)) = 0 ↔
      magnitude subtract (major * 8) (stickyRight (minor*8) (hi-lo)) = 0 := by
    cases subtract
    · have a := Nat.mul_pos (by omega : 0 < major) (Nat.two_pow_pos (hi-1))
      simp only [magnitude, Bool.false_eq_true, if_false]
      omega
    · simp only [magnitude, if_true]
      by_cases eq : hi = lo
      · simp only [eq, Nat.sub_self, sticky_zero_shift, ← Nat.sub_mul, Nat.mul_eq_zero]
        simp
      · have less : stickyRight (minor*8) (hi-lo) < 2^55 := sticky_padded_small minor _ small (by omega)
        have p : lo-1+1 ≤ hi-1 := by omega
        have pow : 2^(lo-1) * 2 ≤ 2^(hi-1) := by
          rw [← Nat.pow_succ]
          exact Nat.pow_le_pow_right (by decide) p
        have hlt : minor * 2^(lo-1) < major * 2^(hi-1) := calc
          _ < (major*2) * 2^(lo-1) := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
          _ = major * (2^(lo-1)*2) := by rw [Nat.mul_assoc, Nat.mul_comm 2]
          _ ≤ _ := Nat.mul_le_mul_left _ pow
        omega
  by_cases h : magnitude subtract (major * 2^(hi-1)) (minor * 2^(lo-1)) = 0
  · rw [h, zeroIff.mp h]
  · rw [bne_iff_ne.mpr h, bne_iff_ne.mpr (fun hz => h (zeroIff.mpr hz))]

theorem finite_path (s : ScalarState) (hi lo major minor : Nat) (negative subtract : Bool)
    (ehi : (s.read (.Regidx 15)).toNat = hi) (elo : (s.read (.Regidx 16)).toNat = lo)
    (mhi : (s.read (.Regidx 6)).toNat = major) (mlo : (s.read (.Regidx 17)).toNat = minor)
    (sign : s.read (.Regidx 28) = if negative then 1#64 else 0)
    (snd : s.read (.Regidx 7) = if subtract then 1#64 else 0)
    (addPos : subtract = false → negative = false)
    (ord : lo ≤ hi) (live : 0 < lo) (loHi : 1023 ≤ hi) (hiHi : hi ≤ 2046)
    (majorL : 2^52 ≤ major) (majorH : major < 2^53) (minorH : minor < 2^53)
    (tie : hi = lo → minor ≤ major)
    (finite : (roundUnits (negative && (magnitude subtract (major*2^(hi-1)) (minor*2^(lo-1)) != 0))
      (magnitude subtract (major*2^(hi-1)) (minor*2^(lo-1)))).2.overflow = false) :
    let raw := magnitude subtract (major*2^(hi-1)) (minor*2^(lo-1))
    let ref := roundUnits (negative && raw != 0) raw
    ∃ fuel out path, fuel ≤ 308 ∧ runUntil 332 fuel 188 s = some (path,out) ∧
      out.read (.Regidx 13) = ref.1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if ref.2.inexact then 1#64 else 0) := by
  dsimp only
  let exact := magnitude subtract (major*2^(hi-1)) (minor*2^(lo-1))
  let approx := magnitude subtract (major*8) (stickyRight (minor*8) (hi-lo))
  let selected := negative && exact != 0
  change (roundUnits selected exact).2.overflow = false at finite
  change ∃ fuel out path, fuel ≤ 308 ∧ runUntil 332 fuel 188 s = some (path,out) ∧
      out.read (.Regidx 13) = (roundUnits selected exact).1 ∧
      out.read (.Regidx 12) = s.read (.Regidx 12) ||| (if (roundUnits selected exact).2.inexact then 1#64 else 0)
  have sem := align_reference selected subtract hi lo major minor ord live (by omega) majorL minorH
  change roundUnits selected exact = roundUnits selected (approx * 2^(hi-4)) at sem
  have selectedEq := aligned_sign hi lo major minor negative subtract ord live majorL minorH
  change selected = (negative && approx != 0) at selectedEq
  rw [sem, selectedEq] at finite ⊢
  obtain ⟨aligned, prefixPath, exec, safe, readHi, readLo, ep, mode, sg, fl⟩ :=
    align_path s 0 (by omega) (by omega) (by omega)
  rw [mhi] at readHi
  rw [mlo, ehi, elo] at readLo
  have expo := (congrArg BitVec.toNat ep).trans ehi
  have boundLo := Nat.lt_of_le_of_lt (sticky_padded_le minor (hi-lo)) (by omega : minor*8 < 2^56)
  have wordOrder : (aligned.read (.Regidx 17)).toNat ≤ (aligned.read (.Regidx 6)).toNat := by
    rw [readHi,readLo]
    by_cases same : hi=lo
    · rw [same, Nat.sub_self, sticky_zero_shift]
      exact Nat.mul_le_mul_right 8 (tie same)
    · have h := sticky_padded_small minor (hi-lo) minorH (by omega)
      omega
  cases subtract
  · have nfalse := addPos rfl
    have zeroSign : (negative && approx != 0) = false := by rw [nfalse]; rfl
    rw [zeroSign] at finite ⊢
    have nn : (aligned.read (.Regidx 6)).toNat + (aligned.read (.Regidx 17)).toNat = approx := by
      unfold approx magnitude
      rw [readHi,readLo]
      rfl
    have select : aligned.read (.Regidx 7) = 0 := mode.trans snd
    have positive : aligned.read (.Regidx 28) = 0 := sg.trans (sign.trans (by rw [nfalse]; rfl))
    obtain ⟨out, tail, run, word, flags⟩ := rounded_add_path aligned hi select positive expo
      (by omega) (by omega) (by omega) (by omega) (by rw [nn]; exact finite)
    rw [nn] at word flags
    exact ⟨13+22, out, _, by decide, runUntil_compose exec run safe, word, flags.trans (congrArg (· ||| _) fl)⟩
  · have nn : (aligned.read (.Regidx 6)).toNat - (aligned.read (.Regidx 17)).toNat = approx := by
      unfold approx magnitude
      rw [readHi,readLo]
      rfl
    have select : aligned.read (.Regidx 7) ≠ 0 := by
      rw [mode, snd]
      decide
    have pos : (roundUnits negative (approx * 2^(hi-4))).2.overflow = false := by
      by_cases zero : approx=0
      · rw [zero, Nat.zero_mul, roundUnits_exact_subnormal (by decide)]
      · simpa only [bne_iff_ne.mpr zero, Bool.and_true] using finite
    obtain ⟨fuel, out, tail, count, run, word, flags⟩ := rounded_subtract_path aligned hi negative select (sg.trans sign)
      expo (by omega) wordOrder (by omega) (by rw [nn]; exact pos)
    rw [nn] at word flags
    exact ⟨13+fuel, out, _, by omega, runUntil_compose exec run safe, word, flags.trans (congrArg (· ||| _) fl)⟩

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.finite_path
