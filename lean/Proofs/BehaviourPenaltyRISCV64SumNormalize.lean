import Models.BehaviourPenaltyRISCV64Scalar
import Proofs.BehaviourPenaltyRounding

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem read_write_other (s : ScalarState) (dst src : regidx) (v : Word) (other : src ≠ dst) :
    (s.write dst v).read src = s.read src := by
  obtain ⟨d⟩ := dst
  obtain ⟨r⟩ := src
  have neq : ¬ ((.Regidx d : regidx) == .Regidx r) = true :=
    fun h => other (congrArg regidx.Regidx (beq_iff_eq.mp (show (d == r) = true from h)).symm)
  unfold ScalarState.read ScalarState.write
  dsimp only
  rw [if_neg neq]

private def sumTop (s : ScalarState) : ScalarState :=
  s.write (.Regidx 5) (s.read (.Regidx 6) >>> (55 : Nat))

private def doubled (s : ScalarState) : ScalarState :=
  (sumTop s).write (.Regidx 6) (s.read (.Regidx 6) <<< (1 : Nat))

private def sumShift (s : ScalarState) : ScalarState :=
  (doubled s).write (.Regidx 15) (s.read (.Regidx 15) - 1)

private theorem guard_nonzero (x : Word) : x >>> (55 : Nat) ≠ 0#64 ↔ 2^55 ≤ x.toNat := by
  have zero : x >>> (55 : Nat) = 0#64 ↔ (x >>> (55 : Nat)).toNat = 0 :=
    ⟨congrArg BitVec.toNat, fun h => BitVec.eq_of_toNat_eq (show (x >>> (55 : Nat)).toNat = (0#64).toNat from h)⟩
  refine (not_congr zero).trans ?_
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

private def site272 := scalarSites[86]'(by decide +kernel)
private theorem find272 : siteAt 272 = some site272 := rfl
private def site276 := scalarSites[87]'(by decide +kernel)
private theorem find276 : siteAt 276 = some site276 := rfl
private def site280 := scalarSites[88]'(by decide +kernel)
private theorem find280 : siteAt 280 = some site280 := rfl
private def site282 := scalarSites[89]'(by decide +kernel)
private theorem find282 : siteAt 282 = some site282 := rfl
private def site284 := scalarSites[90]'(by decide +kernel)
private theorem find284 : siteAt 284 = some site284 := rfl

private theorem step272 (s : ScalarState) : scalarStep site272 s = some (.offset 276, sumTop s) := rfl

private theorem step276 (s : ScalarState) :
    scalarStep site276 (sumTop s) =
      some (.offset (if (s.read (.Regidx 6) >>> (55 : Nat)) != 0 then 290 else 280), sumTop s) := rfl

private theorem step280 (s : ScalarState) :
    scalarStep site280 (sumTop s) = some (.offset 282, doubled s) := rfl

private theorem step282 (s : ScalarState) :
    scalarStep site282 (doubled s) = some (.offset 284, sumShift s) := by
  change some (StepTarget.offset 284, (doubled s).write (.Regidx 15) (s.read (.Regidx 15) + (-1#64))) = _
  unfold sumShift
  rw [BitVec.sub_eq_add_neg]
  rfl

private theorem step284 (s : ScalarState) : scalarStep site284 s = some (.offset 272, s) := rfl

private theorem sum_loop_done (s : ScalarState) (large : s.read (.Regidx 6) >>> (55 : Nat) ≠ 0) (fuel : Nat) :
    runUntil 290 (fuel + 2) 272 s = some ([272, 276], sumTop s) := by
  have step := step276 s
  rw [if_pos (bne_iff_ne.mpr large)] at step
  rw [runUntil_step (by decide) find272 (step272 s), runUntil_step (by decide) find276 step, runUntil_done]
  rfl

private theorem sum_loop_more (s : ScalarState) (small : s.read (.Regidx 6) >>> (55 : Nat) = 0) (fuel : Nat) :
    runUntil 290 (fuel + 5) 272 s =
      (runUntil 290 fuel 272 (sumShift s)).map
        (fun (path, final) => (272 :: 276 :: 280 :: 282 :: 284 :: path, final)) := by
  have step := step276 s
  rw [if_neg (fun h => (bne_iff_ne.mp h) small)] at step
  rw [runUntil_step (by decide) find272 (step272 s), runUntil_step (by decide) find276 step,
    runUntil_step (by decide) find280 (step280 s), runUntil_step (by decide) find282 (step282 s),
    runUntil_step (by decide) find284 (step284 (sumShift s))]
  cases runUntil 290 fuel 272 (sumShift s) with
  | none => rfl
  | some run => cases run; rfl

def sumTrace : Nat → List Nat
  | 0 => [272, 276]
  | n + 1 => [272, 276, 280, 282, 284] ++ sumTrace n

/-- The actual multiply-by-two loop takes at most 55 repetitions and preserves the
    unread portion of the entry state. The finite schedule can use this exact path. -/
theorem sum_normalize (s : ScalarState) (nonzero : (s.read (.Regidx 6)).toNat ≠ 0)
    (fits : (s.read (.Regidx 6)).toNat < 2^56) (extra : Nat) :
    let x := s.read (.Regidx 6)
    let n := 55 - x.toNat.log2
    ∃ out, runUntil 290 (extra + 5*n + 2) 272 s = some (sumTrace n, out) ∧
      (out.read (.Regidx 6)).toNat = x.toNat * 2^n ∧
      out.read (.Regidx 15) = s.read (.Regidx 15) - BitVec.ofNat 64 n ∧
      (∀ r : regidx, r ≠ .Regidx 6 → r ≠ .Regidx 15 → r ≠ .Regidx 5 → out.read r = s.read r) ∧
      out.readWord = s.readWord ∧ out.store = s.store ∧ out.flags = s.flags := by
  dsimp only
  generalize distance : 55 - (s.read (.Regidx 6)).toNat.log2 = n
  induction n generalizing s with
  | zero =>
    have log : (s.read (.Regidx 6)).toNat.log2 = 55 := by
      have upper := (Nat.log2_lt nonzero).2 fits
      omega
    have large := (guard_nonzero _).2 ((Nat.le_log2 nonzero).1 (by omega))
    refine ⟨sumTop s, ?_, by rw [Nat.pow_zero, Nat.mul_one]; rfl, by simp only [BitVec.sub_zero]; rfl, ?_, rfl, rfl, rfl⟩
    · simpa [sumTrace] using sum_loop_done s large extra
    · intro r _ _ keep; exact read_write_other s (.Regidx 5) r _ keep
  | succ n ih =>
    let x := s.read (.Regidx 6)
    have less : x.toNat < 2^55 := (Nat.log2_lt nonzero).1 (by omega)
    have small : x >>> (55 : Nat) = 0 := Classical.byContradiction (fun h => Nat.not_le.mpr less ((guard_nonzero x).1 h))
    let t := sumShift s
    have twice : (t.read (.Regidx 6)).toNat = x.toNat * 2 := by
      change (x <<< (1 : Nat)).toNat = _
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      change (x.toNat * 2) % 18446744073709551616 = x.toNat * 2
      change x.toNat < 36028797018963968 at less
      exact Nat.mod_eq_of_lt (by omega)
    have live : (t.read (.Regidx 6)).toNat ≠ 0 := by rw [twice]; exact Nat.mul_ne_zero nonzero (by decide)
    have advanceFit : (t.read (.Regidx 6)).toNat < 2^56 := by
      rw [twice]
      change x.toNat < 36028797018963968 at less
      change x.toNat * 2 < 72057594037927936
      omega
    have hlog := log2_scale nonzero 1
    have next : 55 - (t.read (.Regidx 6)).toNat.log2 = n := by
      rw [twice, show (2 : Nat) = 2^1 by decide, hlog]
      omega
    obtain ⟨out, run, norm, exp, kept, access, store, flags⟩ := ih t live advanceFit next
    have frame (r : regidx) (h6 : r ≠ .Regidx 6) (h15 : r ≠ .Regidx 15) (h5 : r ≠ .Regidx 5) :
        t.read r = s.read r := by
      unfold t sumShift doubled sumTop
      rw [read_write_other _ _ _ _ h15, read_write_other _ _ _ _ h6, read_write_other _ _ _ _ h5]
    refine ⟨out, ?_, ?_, ?_, fun r a b c => (kept r a b c).trans (frame r a b c), access, store, flags⟩
    · rw [show extra + 5 * (n + 1) + 2 = (extra + 5*n + 2) + 5 by omega,
        sum_loop_more s small, run]
      rfl
    · rw [norm, twice, Nat.pow_succ]
      ac_rfl
    · rw [exp]
      change (s.read (.Regidx 15) - 1) - BitVec.ofNat 64 n =
        s.read (.Regidx 15) - BitVec.ofNat 64 (n + 1)
      rw [BitVec.ofNat_add, BitVec.sub_sub]
      congr 1
      exact BitVec.add_comm (1#64) _

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.sum_normalize
