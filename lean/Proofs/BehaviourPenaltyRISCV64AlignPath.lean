import Proofs.BehaviourPenaltyRISCV64AlignWord

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem lessWord (x y : Word) : zopz0zI_u x y = true ↔ x.toNat < y.toNat := by
  change decide (Int.ofNat x.toNat < Int.ofNat y.toNat) = true ↔ _
  rw [decide_eq_true_eq]
  exact Int.ofNat_lt

theorem lessEqualWord (x y : Word) : zopz0zKzJ_u x y = true ↔ y.toNat ≤ x.toNat := by
  change decide (Int.ofNat y.toNat ≤ Int.ofNat x.toNat) = true ↔ _
  rw [decide_eq_true_eq]
  exact Int.ofNat_le

private theorem variableLeft (x y : Word) :
    Sail.shift_bits_left x (Sail.BitVec.extractLsb y 5 0) = x <<< (y.toNat % 64) := by
  change x <<< (y.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem variableRight (x y : Word) :
    Sail.shift_bits_right x (Sail.BitVec.extractLsb y 5 0) = x >>> (y.toNat % 64) := by
  change x >>> (y.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem align_path (s : ScalarState) (fuel : Nat)
    (ordered : (s.read (.Regidx 16)).toNat ≤ (s.read (.Regidx 15)).toNat)
    (hiBound : (s.read (.Regidx 6)).toNat < 2^53) (loBound : (s.read (.Regidx 17)).toNat < 2^53) :
    let d := (s.read (.Regidx 15)).toNat - (s.read (.Regidx 16)).toNat
    ∃ out path, runUntil 234 (fuel+13) 188 s = some (path, out) ∧ 332 ∉ path ∧
      (out.read (.Regidx 6)).toNat = (s.read (.Regidx 6)).toNat * 8 ∧
      (out.read (.Regidx 17)).toNat = stickyRight ((s.read (.Regidx 17)).toNat * 8) d ∧
      out.read (.Regidx 15) = s.read (.Regidx 15) ∧
      out.read (.Regidx 7) = s.read (.Regidx 7) ∧
      out.read (.Regidx 28) = s.read (.Regidx 28) ∧ out.read (.Regidx 12) = s.read (.Regidx 12) := by
  dsimp only
  let hi := s.read (.Regidx 6) <<< (3 : Nat)
  let lo := s.read (.Regidx 17) <<< (3 : Nat)
  let dist := s.read (.Regidx 15) - s.read (.Regidx 16)
  let d := (s.read (.Regidx 15)).toNat - (s.read (.Regidx 16)).toNat
  have distance : dist.toNat = d := BitVec.toNat_sub_of_le ordered
  have pad (w : Word) (bound : w.toNat < 2^53) : (w <<< (3 : Nat)).toNat = w.toNat * 8 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hiNat := pad (s.read (.Regidx 6)) hiBound
  have loNat := pad (s.read (.Regidx 17)) loBound
  let delta := (64#64) - dist
  let outside := Sail.shift_bits_left lo (Sail.BitVec.extractLsb delta 5 0)
  let shifted := Sail.shift_bits_right lo (Sail.BitVec.extractLsb dist 5 0)
  let s1 := s.write (.Regidx 6) hi
  let s2 := s1.write (.Regidx 17) lo
  let s3 := s2.write (.Regidx 5) dist
  let s4 := s3.write (.Regidx 29) 64
  let s5 := s4.write (.Regidx 29) delta
  let s6 := s5.write (.Regidx 29) outside
  let s7 := s6.write (.Regidx 29) (nonzeroBit outside)
  let s8 := s7.write (.Regidx 17) shifted
  let s9 := s8.write (.Regidx 17) (shifted ||| nonzeroBit outside)
  let far := s4.write (.Regidx 17) (nonzeroBit lo)
  let at188 := scalarSites[62]'(by decide +kernel)
  have fetch188 : siteAt 188 = some at188 := rfl
  let at190 := scalarSites[63]'(by decide +kernel)
  have fetch190 : siteAt 190 = some at190 := rfl
  let at192 := scalarSites[64]'(by decide +kernel)
  have fetch192 : siteAt 192 = some at192 := rfl
  let at196 := scalarSites[65]'(by decide +kernel)
  have fetch196 : siteAt 196 = some at196 := rfl
  let at200 := scalarSites[66]'(by decide +kernel)
  have fetch200 : siteAt 200 = some at200 := rfl
  let at204 := scalarSites[67]'(by decide +kernel)
  have fetch204 : siteAt 204 = some at204 := rfl
  let at208 := scalarSites[68]'(by decide +kernel)
  have fetch208 : siteAt 208 = some at208 := rfl
  let at212 := scalarSites[69]'(by decide +kernel)
  have fetch212 : siteAt 212 = some at212 := rfl
  let at216 := scalarSites[70]'(by decide +kernel)
  have fetch216 : siteAt 216 = some at216 := rfl
  let at220 := scalarSites[71]'(by decide +kernel)
  have fetch220 : siteAt 220 = some at220 := rfl
  let at224 := scalarSites[72]'(by decide +kernel)
  have fetch224 : siteAt 224 = some at224 := rfl
  let at228 := scalarSites[73]'(by decide +kernel)
  have fetch228 : siteAt 228 = some at228 := rfl
  let at230 := scalarSites[74]'(by decide +kernel)
  have fetch230 : siteAt 230 = some at230 := rfl
  have step188 : scalarStep at188 s = some (.offset 190, s1) := rfl
  have step190 : scalarStep at190 s1 = some (.offset 192, s2) := rfl
  have step192 : scalarStep at192 s2 = some (.offset 196, s3) := rfl
  have step196 : scalarStep at196 s3 = some (.offset (if dist == 0 then 234 else 200), s3) := rfl
  have step200 : scalarStep at200 s3 = some (.offset 204, s4) := rfl
  have step204 : scalarStep at204 s4 = some (.offset (if zopz0zKzJ_u dist 64#64 then 230 else 208), s4) := rfl
  have step208 : scalarStep at208 s4 = some (.offset 212, s5) := rfl
  have step212 : scalarStep at212 s5 = some (.offset 216, s6) := rfl
  have step216 : scalarStep at216 s6 = some (.offset 220, s7) := rfl
  have step220 : scalarStep at220 s7 = some (.offset 224, s8) := rfl
  have step224 : scalarStep at224 s8 = some (.offset 228, s9) := rfl
  have step228 : scalarStep at228 s9 = some (.offset 234, s9) := rfl
  have step230 : scalarStep at230 s4 = some (.offset 234, far) := rfl
  have exp := align_uses_sticky lo d
  rw [loNat] at exp
  rw [runUntil_step (by decide) fetch188 step188, runUntil_step (by decide) fetch190 step190,
    runUntil_step (by decide) fetch192 step192]
  by_cases zero : dist = 0
  · have d0 : d = 0 := by rw [← distance, zero]; rfl
    rw [if_pos (beq_iff_eq.mpr zero)] at step196
    rw [runUntil_step (by decide) fetch196 step196, runUntil_done]
    refine ⟨s3, [188, 190, 192, 196], rfl, by decide, hiNat, ?_, rfl, rfl, rfl, rfl⟩
    change lo.toNat = stickyRight ((s.read (.Regidx 17)).toNat * 8) d
    rw [d0, loNat]
    simp [stickyRight, Nat.mod_one]
  · rw [if_neg (fun h => zero (beq_iff_eq.mp h))] at step196
    rw [runUntil_step (by decide) fetch196 step196, runUntil_step (by decide) fetch200 step200]
    by_cases large : 64 ≤ d
    · rw [if_pos (lessEqualWord dist 64#64 |>.mpr (by change 64 ≤ dist.toNat; rw [distance]; exact large))] at step204
      rw [runUntil_step (by decide) fetch204 step204, runUntil_step (by decide) fetch230 step230, runUntil_done]
      refine ⟨far, [188, 190, 192, 196, 200, 204, 230], rfl, by decide, hiNat, ?_, rfl, rfl, rfl, rfl⟩
      rw [if_pos large] at exp
      exact exp
    · rw [if_neg (fun h => large (by
        have raw := (lessEqualWord dist 64#64).mp h
        change 64 ≤ dist.toNat at raw
        rw [distance] at raw
        exact raw))] at step204
      rw [runUntil_step (by decide) fetch204 step204, runUntil_step (by decide) fetch208 step208,
        runUntil_step (by decide) fetch212 step212, runUntil_step (by decide) fetch216 step216,
        runUntil_step (by decide) fetch220 step220, runUntil_step (by decide) fetch224 step224,
        runUntil_step (by decide) fetch228 step228, runUntil_done]
      refine ⟨s9, [188, 190, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228],
        rfl, by decide, hiNat, ?_, rfl, rfl, rfl, rfl⟩
      have positive : 0 < d := by
        apply Nat.pos_of_ne_zero
        intro h
        apply zero
        exact BitVec.eq_of_toNat_eq (distance.trans h)
      have deltaNat : delta.toNat = 64 - d := by
        have before : dist ≤ 64#64 := by change dist.toNat ≤ 64; rw [distance]; omega
        rw [BitVec.toNat_sub_of_le before, distance]
        rfl
      have outsideEq : outside = lo <<< (64-d) := by
        unfold outside
        rw [variableLeft, deltaNat, Nat.mod_eq_of_lt (by omega : 64-d < 64)]
      have shiftedEq : shifted = lo >>> d := by
        unfold shifted
        rw [variableRight, distance, Nat.mod_eq_of_lt (by omega : d < 64)]
      change (shifted ||| nonzeroBit outside).toNat = _
      rw [outsideEq, shiftedEq]
      rw [if_neg large] at exp
      exact exp

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.align_path
