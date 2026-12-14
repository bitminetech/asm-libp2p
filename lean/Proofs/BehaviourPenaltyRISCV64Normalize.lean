import Models.BehaviourPenaltyRISCV64Scalar
import Proofs.BehaviourPenaltyRounding

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

private def countBranch : Site := ⟨74, .base 0x0005c563, .BTYPE (10, .Regidx 0, .Regidx 11, .BLT),
   .BTYPE (10, .Regidx 0, .Regidx 11, .BLT)⟩

private def countShift : Site := ⟨78, .compressed 0x0586, .C_SLLI (1, .Regidx 11),
   .SHIFTIOP (1, .Regidx 11, .Regidx 11, .SLLI)⟩

private def countExponent : Site := ⟨80, .compressed 0x187d, .C_ADDI (0x3f, .Regidx 16),
   .ITYPE (0xfff, .Regidx 16, .Regidx 16, .ADDI)⟩

private def countRepeat : Site := ⟨82, .compressed 0xbfe5, .C_J 0x7fc, .JAL (0x1ffff8, .Regidx 0)⟩

private theorem fetch74 : siteAt 74 = some countBranch := rfl
private theorem fetch78 : siteAt 78 = some countShift := rfl
private theorem fetch80 : siteAt 80 = some countExponent := rfl
private theorem fetch82 : siteAt 82 = some countRepeat := rfl

private theorem step_count_branch (s : ScalarState) :
    scalarStep countBranch s =
      some (.offset (if (s.read (.Regidx 11)).msb then 84 else 78), s) := by
  have zero : s.read (.Regidx 0) = 0 := rfl
  simp only [scalarStep, countBranch, branchTaken, zero, zopz0zI_s, decide_eq_true_eq]
  change some (StepTarget.offset (if (s.read (.Regidx 11)).toInt < 0 then 84 else 78), s) = _
  rw [BitVec.toInt_eq_msb_cond]
  have bound := (s.read (.Regidx 11)).isLt
  cases (s.read (.Regidx 11)).msb
  · simp only [Bool.false_eq_true, if_false]
    rw [if_neg (by omega)]
  · simp only [if_true]
    rw [if_pos (by omega)]

private theorem step_count_shift (s : ScalarState) :
    scalarStep countShift s = some (.offset 80, s.write (.Regidx 11) (s.read (.Regidx 11) <<< (1 : Nat))) := rfl

private theorem step_count_exp (s : ScalarState) :
    scalarStep countExponent s = some (.offset 82, s.write (.Regidx 16) (s.read (.Regidx 16) - 1)) := by
  change some (StepTarget.offset 82, s.write (.Regidx 16) (s.read (.Regidx 16) + (-1#64))) = _
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem step_count_repeat (s : ScalarState) :
    scalarStep countRepeat s = some (.offset 74, s) := rfl

private theorem count_loop_done (s : ScalarState) (large : (s.read (.Regidx 11)).msb = true) (fuel : Nat) :
    runUntil 84 (fuel + 1) 74 s = some ([74], s) := by
  have step := step_count_branch s
  rw [large, if_pos rfl] at step
  rw [runUntil_step (by decide) fetch74 step, runUntil_done]
  rfl

private def shiftCount (s : ScalarState) : ScalarState :=
  (s.write (.Regidx 11) (s.read (.Regidx 11) <<< (1 : Nat))).write
    (.Regidx 16) (s.read (.Regidx 16) - 1)

private theorem count_loop_more (s : ScalarState) (small : (s.read (.Regidx 11)).msb = false) (fuel : Nat) :
    runUntil 84 (fuel + 4) 74 s =
      (runUntil 84 fuel 74 (shiftCount s)).map (fun (path, final) => (74 :: 78 :: 80 :: 82 :: path, final)) := by
  have step := step_count_branch s
  rw [small, if_neg (by decide)] at step
  let shifted := s.write (.Regidx 11) (s.read (.Regidx 11) <<< (1 : Nat))
  have exp : scalarStep countExponent shifted = some (.offset 82, shiftCount s) :=
    step_count_exp shifted
  rw [show fuel + 4 = ((fuel + 1) + 1 + 1) + 1 by omega]
  rw [runUntil_step (by decide) fetch74 step,
    runUntil_step (by decide) fetch78 (step_count_shift s),
    runUntil_step (by decide) fetch80 exp,
    runUntil_step (by decide) fetch82 (step_count_repeat (shiftCount s))]
  cases execute : runUntil 84 fuel 74 (shiftCount s) with
  | none => rfl
  | some run => cases run; rfl

private theorem msb_bound (x : Word) : x.msb = true ↔ 2^63 ≤ x.toNat := by
  rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by decide)]
  change _ ↔ _
  rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  change decide (x.toNat / 2^63 % 2 = 1) = true ↔ _
  simp only [decide_eq_true_eq]
  have := x.isLt
  omega

private theorem normalized_amount (x : Word) (nz : x.toNat ≠ 0) :
    2^63 ≤ x.toNat * 2^(63 - x.toNat.log2) ∧ x.toNat * 2^(63 - x.toNat.log2) < 2^64 := by
  have hi : x.toNat.log2 ≤ 63 := by
    have := (Nat.log2_lt nz).2 x.isLt
    omega
  have log := log2_scale nz (63 - x.toNat.log2)
  have measure : (x.toNat * 2^(63 - x.toNat.log2)).log2 = 63 := by omega
  have nonzero := Nat.mul_ne_zero nz (Nat.ne_of_gt (Nat.two_pow_pos (63 - x.toNat.log2)))
  exact ⟨(Nat.le_log2 nonzero).1 (by omega), (Nat.log2_lt nonzero).1 (by omega)⟩

def countTrace : Nat → List Nat
  | 0 => [74]
  | n + 1 => [74, 78, 80, 82] ++ countTrace n

/-- The actual multiply-by-two loop takes at most 63 repetitions and preserves the
    unread portion of the entry state. The finite schedule can use this exact path. -/
theorem count_normalize (s : ScalarState) (nonzero : (s.read (.Regidx 11)).toNat ≠ 0) (extra : Nat) :
    let x := s.read (.Regidx 11)
    let n := 63 - x.toNat.log2
    ∃ out, runUntil 84 (extra + 4*n + 1) 74 s = some (countTrace n, out) ∧
      (out.read (.Regidx 11)).toNat = x.toNat * 2^n ∧
      out.read (.Regidx 16) = s.read (.Regidx 16) - BitVec.ofNat 64 n ∧
      (∀ r : regidx, r ≠ .Regidx 11 → r ≠ .Regidx 16 → out.read r = s.read r) ∧
      out.readWord = s.readWord ∧ out.store = s.store ∧ out.flags = s.flags := by
  dsimp only
  generalize distance : 63 - (s.read (.Regidx 11)).toNat.log2 = n
  induction n generalizing s with
  | zero =>
    have log : (s.read (.Regidx 11)).toNat.log2 = 63 := by
      have upper := (Nat.log2_lt nonzero).2 (s.read (.Regidx 11)).isLt
      omega
    have large := (msb_bound _).2 ((Nat.le_log2 nonzero).1 (by omega))
    refine ⟨s, ?_, by simp, by simp, fun _ _ _ => rfl, rfl, rfl, rfl⟩
    simpa [countTrace] using count_loop_done s large extra
  | succ n ih =>
    let x := s.read (.Regidx 11)
    have less : x.toNat < 2^63 := (Nat.log2_lt nonzero).1 (by omega)
    have small : x.msb = false := Bool.eq_false_iff.mpr (fun h => Nat.not_le.mpr less ((msb_bound x).1 h))
    let t := shiftCount s
    have twice : (t.read (.Regidx 11)).toNat = x.toNat * 2 := by
      change (x <<< (1 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      change (x.toNat * 2) % 18446744073709551616 = x.toNat * 2
      change x.toNat < 9223372036854775808 at less
      exact Nat.mod_eq_of_lt (by omega)
    have live : (t.read (.Regidx 11)).toNat ≠ 0 := by rw [twice]; exact Nat.mul_ne_zero nonzero (by decide)
    have hlog := log2_scale nonzero 1
    have next : 63 - (t.read (.Regidx 11)).toNat.log2 = n := by
      rw [twice, show (2 : Nat) = 2^1 by decide, hlog]
      omega
    obtain ⟨out, run, norm, exp, kept, access, store, flags⟩ := ih t live next
    have frame (r : regidx) (h11 : r ≠ .Regidx 11) (h16 : r ≠ .Regidx 16) :
        t.read r = s.read r := by
      obtain ⟨r⟩ := r
      have n11 : ¬ ((11#5) == r) = true := fun eq => h11 (congrArg regidx.Regidx (beq_iff_eq.mp eq).symm)
      have n16 : ¬ ((16#5) == r) = true := fun eq => h16 (congrArg regidx.Regidx (beq_iff_eq.mp eq).symm)
      simp only [t, shiftCount, ScalarState.read, ScalarState.write]
      split
      · rfl
      · have expOther : ¬ ((.Regidx 16 : regidx) == .Regidx r) = true := n16
        have valOther : ¬ ((.Regidx 11 : regidx) == .Regidx r) = true := n11
        rw [if_neg expOther, if_neg valOther]
    refine ⟨out, ?_, ?_, ?_, fun r a b => (kept r a b).trans (frame r a b), access, store, flags⟩
    · rw [show extra + 4 * (n + 1) + 1 = (extra + 4*n + 1) + 4 by omega,
        count_loop_more s small, run]
      rfl
    · rw [norm, twice, Nat.pow_succ]
      ac_rfl
    · rw [exp]
      change (s.read (.Regidx 16) - 1) - BitVec.ofNat 64 n =
        s.read (.Regidx 16) - BitVec.ofNat 64 (n + 1)
      rw [BitVec.ofNat_add, BitVec.sub_sub]
      congr 1
      exact BitVec.add_comm (1#64) _

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.count_normalize
