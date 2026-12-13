import Proofs.BehaviourPenaltyRISCV64Fields

noncomputable section

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

/-- Immediate fields of the checked entry, without projecting the rounding result. -/
theorem entry_path (s : ScalarState) (fuel : Nat) :
    let old := s.read (.Regidx 13)
    let count := s.read (.Regidx 11)
    let special := counterExponent old = 2047
    let value := if special then specialValue old
      else if count = 0 ∧ counterMagnitude old = 0 then 0 else old
    ∃ out path, runUntil (if count = 0 then 332 else 74) (fuel+17) 4 s = some (path, out) ∧
      332 ∉ path ∧ out.read (.Regidx 13) = value ∧
      out.read (.Regidx 12) = (if special then specialFlags old else 0) ∧
      out.read (.Regidx 11) = count ∧ out.read (.Regidx 14) = counterMagnitude old ∧
      out.read (.Regidx 15) = counterExponent old ∧
      (count ≠ 0 → out.read (.Regidx 16) = 1086 ∧
        out.read (.Regidx 31) = (if special then 1 else 0)) := by
  dsimp only
  let old := s.read (.Regidx 13)
  let cnt := s.read (.Regidx 11)
  let mag := counterMagnitude old
  let exp := counterExponent old
  let top := fractionTop old
  let quiet := top >>> (63 : Nat)
  let s1 := s.write (.Regidx 12) 0
  let s2 := s1.write (.Regidx 14) (old <<< (1 : Nat))
  let s3 := s2.write (.Regidx 14) mag
  let s4 := s3.write (.Regidx 15) exp
  let s5 := s4.write (.Regidx 5) 2047
  let zero := s5.write (.Regidx 13) 0
  let spec := s5.write (.Regidx 5) top
  let probe := spec.write (.Regidx 5) quiet
  let signal := probe.write (.Regidx 12) 16
  let nan (t : ScalarState) := (t.write (.Regidx 13) 0xfff000).write (.Regidx 13) 0x7ff8000000000000
  let norm (t : ScalarState) (sp : Word) := (t.write (.Regidx 31) sp).write (.Regidx 16) 1086
  let at4 := scalarSites[2]'(by decide +kernel)
  have fetch4 : siteAt 4 = some at4 := rfl
  have step4 : scalarStep at4 s = some (.offset 6, s1) := rfl
  let at6 := scalarSites[3]'(by decide +kernel)
  have fetch6 : siteAt 6 = some at6 := rfl
  have step6 : scalarStep at6 s1 = some (.offset 10, s2) := rfl
  let at10 := scalarSites[4]'(by decide +kernel)
  have fetch10 : siteAt 10 = some at10 := rfl
  have step10 : scalarStep at10 s2 = some (.offset 12, s3) := rfl
  let at12 := scalarSites[5]'(by decide +kernel)
  have fetch12 : siteAt 12 = some at12 := rfl
  have step12 : scalarStep at12 s3 = some (.offset 16, s4) := rfl
  let at16 := scalarSites[6]'(by decide +kernel)
  have fetch16 : siteAt 16 = some at16 := rfl
  have step16 : scalarStep at16 s4 = some (.offset 20, s5) := rfl
  let at20 := scalarSites[7]'(by decide +kernel)
  have fetch20 : siteAt 20 = some at20 := rfl
  have step20 : scalarStep at20 s5 = some (.offset (if exp == 2047 then 34 else 24), s5) := rfl
  let at24 := scalarSites[8]'(by decide +kernel)
  have fetch24 : siteAt 24 = some at24 := rfl
  have step24 : scalarStep at24 s5 = some (.offset (if cnt != 0 then 68 else 26), s5) := rfl
  let at26 := scalarSites[9]'(by decide +kernel)
  have fetch26 : siteAt 26 = some at26 := rfl
  have step26 : scalarStep at26 s5 = some (.offset (if mag != 0 then 332 else 30), s5) := rfl
  let at30 := scalarSites[10]'(by decide +kernel)
  have fetch30 : siteAt 30 = some at30 := rfl
  have step30 : scalarStep at30 s5 = some (.offset 32, zero) := rfl
  let at32 := scalarSites[11]'(by decide +kernel)
  have fetch32 : siteAt 32 = some at32 := rfl
  have step32 : scalarStep at32 zero = some (.offset 332, zero) := rfl
  let at34 := scalarSites[12]'(by decide +kernel)
  have fetch34 : siteAt 34 = some at34 := rfl
  have step34 : scalarStep at34 s5 = some (.offset 38, spec) := rfl
  let at38 := scalarSites[13]'(by decide +kernel)
  have fetch38 : siteAt 38 = some at38 := rfl
  have step38 : scalarStep at38 spec = some (.offset (if top == 0 then 60 else 42), spec) := rfl
  let at42 := scalarSites[14]'(by decide +kernel)
  have fetch42 : siteAt 42 = some at42 := rfl
  have step42 : scalarStep at42 spec = some (.offset 46, probe) := rfl
  let at46 := scalarSites[15]'(by decide +kernel)
  have fetch46 : siteAt 46 = some at46 := rfl
  have step46 : scalarStep at46 probe = some (.offset (if quiet != 0 then 54 else 50), probe) := rfl
  let at50 := scalarSites[16]'(by decide +kernel)
  have fetch50 : siteAt 50 = some at50 := rfl
  have step50 : scalarStep at50 probe = some (.offset 54, signal) := by
    change some (StepTarget.offset 54, probe.write (.Regidx 12) (0#64 ||| 16#64)) = _
    rw [BitVec.zero_or]
    rfl
  let at54 := scalarSites[17]'(by decide +kernel)
  have fetch54 : siteAt 54 = some at54 := rfl
  have step54 (t : ScalarState) : scalarStep at54 t = some (.offset 58, t.write (.Regidx 13) 0xfff000) := rfl
  let at58 := scalarSites[18]'(by decide +kernel)
  have fetch58 : siteAt 58 = some at58 := rfl
  have shift58 (t : ScalarState) : scalarStep at58 t =
      some (.offset 60, t.write (.Regidx 13) (t.read (.Regidx 13) <<< (39 : Nat))) := rfl
  have step58 (t : ScalarState) : scalarStep at58 (t.write (.Regidx 13) 0xfff000) = some (.offset 60, nan t) := by
    have bits : (0xfff000#64 <<< (39 : Nat)) = 0x7ff8000000000000#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      decide
    let t1 := t.write (.Regidx 13) 0xfff000
    have value : t1.read (.Regidx 13) = 0xfff000#64 := rfl
    have result := (congrArg (fun w : Word => w <<< (39 : Nat)) value).trans bits
    exact (shift58 t1).trans (congrArg (fun w => some (StepTarget.offset 60, t1.write (.Regidx 13) w)) result)
  let at60 := scalarSites[19]'(by decide +kernel)
  have fetch60 : siteAt 60 = some at60 := rfl
  have step60 (t : ScalarState) : scalarStep at60 t = some (.offset (if t.read (.Regidx 11) == 0 then 332 else 64), t) := rfl
  let at64 := scalarSites[20]'(by decide +kernel)
  have fetch64 : siteAt 64 = some at64 := rfl
  have step64 (t : ScalarState) : scalarStep at64 t = some (.offset 66, t.write (.Regidx 31) 1) := rfl
  let at66 := scalarSites[21]'(by decide +kernel)
  have fetch66 : siteAt 66 = some at66 := rfl
  have step66 (t : ScalarState) : scalarStep at66 t = some (.offset 70, t) := rfl
  let at68 := scalarSites[22]'(by decide +kernel)
  have fetch68 : siteAt 68 = some at68 := rfl
  have step68 : scalarStep at68 s5 = some (.offset 70, s5.write (.Regidx 31) 0) := rfl
  let at70 := scalarSites[23]'(by decide +kernel)
  have fetch70 : siteAt 70 = some at70 := rfl
  have step70 (t : ScalarState) : scalarStep at70 t = some (.offset 74, t.write (.Regidx 16) 1086) := rfl

  have start (endAt : Nat) (k : Nat) (good : endAt = 74 ∨ endAt = 332) :
      runUntil endAt (k+5) 4 s = (runUntil endAt k 20 s5).map
        (fun (path,out) => ([4,6,10,12,16] ++ path,out)) := by
    rcases good with rfl | rfl <;>
      rw [runUntil_step (by decide) fetch4 step4, runUntil_step (by decide) fetch6 step6,
        runUntil_step (by decide) fetch10 step10, runUntil_step (by decide) fetch12 step12,
        runUntil_step (by decide) fetch16 step16] <;>
      cases runUntil _ k 20 s5 <;> rfl

  change ∃ out path, runUntil (if cnt = 0 then 332 else 74) (fuel+17) 4 s = some (path,out) ∧
    332 ∉ path ∧ out.read (.Regidx 13) = (if exp = 2047 then specialValue old
      else if cnt = 0 ∧ mag = 0 then 0 else old) ∧
    out.read (.Regidx 12) = (if exp = 2047 then specialFlags old else 0) ∧
    out.read (.Regidx 11) = cnt ∧ out.read (.Regidx 14) = mag ∧
    out.read (.Regidx 15) = exp ∧ (cnt ≠ 0 → out.read (.Regidx 16) = 1086 ∧
      out.read (.Regidx 31) = (if exp = 2047 then 1 else 0))

  by_cases special : exp = 2047
  · rw [if_pos special, if_pos special]
    simp only [if_pos special]
    rw [if_pos (beq_iff_eq.mpr special)] at step20
    by_cases fzero : top = 0
    · have v : specialValue old = old := if_pos fzero
      have f : specialFlags old = 0 := if_neg (fun h => h.1 fzero)
      rw [if_pos (beq_iff_eq.mpr fzero)] at step38
      by_cases czero : cnt = 0
      · rw [if_pos czero]
        have branch : scalarStep at60 spec = some (.offset 332, spec) := by
          simpa only [show spec.read (.Regidx 11) = cnt from rfl, czero, beq_self_eq_true, if_true] using step60 spec
        rw [start 332 (fuel+12) (Or.inr rfl), runUntil_step (by decide) fetch20 step20,
          runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
          runUntil_step (by decide) fetch60 branch, runUntil_done]
        exact ⟨spec, [4, 6, 10, 12, 16, 20, 34, 38, 60], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun h => False.elim (h czero)⟩
      · rw [if_neg czero]
        have branch : scalarStep at60 spec = some (.offset 64, spec) := by
          simpa only [show spec.read (.Regidx 11) = cnt from rfl, if_neg (fun h => czero (beq_iff_eq.mp h))] using step60 spec
        rw [start 74 (fuel+12) (Or.inl rfl), runUntil_step (by decide) fetch20 step20,
          runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
          runUntil_step (by decide) fetch60 branch, runUntil_step (by decide) fetch64 (step64 spec),
          runUntil_step (by decide) fetch66 (step66 _), runUntil_step (by decide) fetch70 (step70 _), runUntil_done]
        exact ⟨norm spec 1, [4, 6, 10, 12, 16, 20, 34, 38, 60, 64, 66, 70], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩
    · rw [if_neg (fun h => fzero (beq_iff_eq.mp h))] at step38
      by_cases qzero : quiet = 0
      · have selected : scalarStep at46 probe = some (.offset 50, probe) := by
          rw [if_neg (fun h => (bne_iff_ne.mp h) qzero)] at step46
          exact step46
        have v : specialValue old = 0x7ff8000000000000 := if_neg fzero
        have f : specialFlags old = 16 := if_pos ⟨fzero,qzero⟩
        by_cases czero : cnt = 0
        · rw [if_pos czero]
          have branch : scalarStep at60 (nan signal) = some (.offset 332, nan signal) := by
            simpa only [show (nan signal).read (.Regidx 11) = cnt from rfl,
              if_pos (beq_iff_eq.mpr czero)] using step60 (nan signal)
          rw [start 332 (fuel+12) (Or.inr rfl), runUntil_step (by decide) fetch20 step20,
            runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
            runUntil_step (by decide) fetch42 step42, runUntil_step (by decide) fetch46 selected,
            runUntil_step (by decide) fetch50 step50,
            runUntil_step (by decide) fetch54 (step54 signal), runUntil_step (by decide) fetch58 (step58 signal),
            runUntil_step (by decide) fetch60 branch,
            runUntil_done]
          exact ⟨nan signal, [4, 6, 10, 12, 16, 20, 34, 38, 42, 46, 50, 54, 58, 60], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun h => False.elim (h czero)⟩
        · rw [if_neg czero]
          have branch : scalarStep at60 (nan signal) = some (.offset 64, nan signal) := by
            simpa only [show (nan signal).read (.Regidx 11) = cnt from rfl,
              if_neg (fun h => czero (beq_iff_eq.mp h))] using step60 (nan signal)
          rw [start 74 (fuel+12) (Or.inl rfl), runUntil_step (by decide) fetch20 step20,
            runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
            runUntil_step (by decide) fetch42 step42, runUntil_step (by decide) fetch46 selected,
            runUntil_step (by decide) fetch50 step50,
            runUntil_step (by decide) fetch54 (step54 signal), runUntil_step (by decide) fetch58 (step58 signal),
            runUntil_step (by decide) fetch60 branch,
            runUntil_step (by decide) fetch64 (step64 _), runUntil_step (by decide) fetch66 (step66 _), runUntil_step (by decide) fetch70 (step70 _),
            runUntil_done]
          exact ⟨norm (nan signal) 1, [4, 6, 10, 12, 16, 20, 34, 38, 42, 46, 50, 54, 58, 60, 64, 66, 70], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩
      · have selected : scalarStep at46 probe = some (.offset 54, probe) := by
          rw [if_pos (bne_iff_ne.mpr qzero)] at step46
          exact step46
        have v : specialValue old = 0x7ff8000000000000 := if_neg fzero
        have f : specialFlags old = 0 := if_neg (fun h => qzero h.2)
        by_cases czero : cnt = 0
        · rw [if_pos czero]
          have branch : scalarStep at60 (nan probe) = some (.offset 332, nan probe) := by
            simpa only [show (nan probe).read (.Regidx 11) = cnt from rfl,
              if_pos (beq_iff_eq.mpr czero)] using step60 (nan probe)
          rw [start 332 (fuel+12) (Or.inr rfl), runUntil_step (by decide) fetch20 step20,
            runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
            runUntil_step (by decide) fetch42 step42, runUntil_step (by decide) fetch46 selected,
            runUntil_step (by decide) fetch54 (step54 probe), runUntil_step (by decide) fetch58 (step58 probe),
            runUntil_step (by decide) fetch60 branch,
            runUntil_done]
          exact ⟨nan probe, [4, 6, 10, 12, 16, 20, 34, 38, 42, 46, 54, 58, 60], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun h => False.elim (h czero)⟩
        · rw [if_neg czero]
          have branch : scalarStep at60 (nan probe) = some (.offset 64, nan probe) := by
            simpa only [show (nan probe).read (.Regidx 11) = cnt from rfl,
              if_neg (fun h => czero (beq_iff_eq.mp h))] using step60 (nan probe)
          rw [start 74 (fuel+12) (Or.inl rfl), runUntil_step (by decide) fetch20 step20,
            runUntil_step (by decide) fetch34 step34, runUntil_step (by decide) fetch38 step38,
            runUntil_step (by decide) fetch42 step42, runUntil_step (by decide) fetch46 selected,
            runUntil_step (by decide) fetch54 (step54 probe), runUntil_step (by decide) fetch58 (step58 probe),
            runUntil_step (by decide) fetch60 branch,
            runUntil_step (by decide) fetch64 (step64 _), runUntil_step (by decide) fetch66 (step66 _), runUntil_step (by decide) fetch70 (step70 _),
            runUntil_done]
          exact ⟨norm (nan probe) 1, [4, 6, 10, 12, 16, 20, 34, 38, 42, 46, 54, 58, 60, 64, 66, 70], rfl, by decide, v.symm, f.symm, rfl, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩

  · rw [if_neg special, if_neg special]
    simp only [if_neg special]
    rw [if_neg (fun h => special (beq_iff_eq.mp h))] at step20
    by_cases czero : cnt = 0
    · rw [if_pos czero]
      rw [if_neg (fun h => (bne_iff_ne.mp h) czero)] at step24
      rw [start 332 (fuel+12) (Or.inr rfl), runUntil_step (by decide) fetch20 step20,
        runUntil_step (by decide) fetch24 step24]
      by_cases mzero : mag = 0
      · rw [if_pos (And.intro czero mzero)]
        rw [if_neg (fun h => (bne_iff_ne.mp h) mzero)] at step26
        rw [runUntil_step (by decide) fetch26 step26, runUntil_step (by decide) fetch30 step30,
          runUntil_step (by decide) fetch32 step32, runUntil_done]
        exact ⟨zero, [4, 6, 10, 12, 16, 20, 24, 26, 30, 32], rfl, by decide, rfl, rfl, rfl, rfl, rfl, fun h => False.elim (h czero)⟩
      · rw [if_neg (show ¬ (cnt = 0 ∧ mag = 0) from fun h => mzero h.2)]
        rw [if_pos (bne_iff_ne.mpr mzero)] at step26
        rw [runUntil_step (by decide) fetch26 step26, runUntil_done]
        exact ⟨s5, [4, 6, 10, 12, 16, 20, 24, 26], rfl, by decide, rfl, rfl, rfl, rfl, rfl, fun h => False.elim (h czero)⟩
    · rw [if_neg czero, if_neg (show ¬ (cnt = 0 ∧ mag = 0) from fun h => czero h.1)]
      rw [if_pos (bne_iff_ne.mpr czero)] at step24
      rw [start 74 (fuel+12) (Or.inl rfl), runUntil_step (by decide) fetch20 step20,
        runUntil_step (by decide) fetch24 step24, runUntil_step (by decide) fetch68 step68,
        runUntil_step (by decide) fetch70 (step70 _), runUntil_done]
      exact ⟨norm s5 0, [4, 6, 10, 12, 16, 20, 24, 68, 70], rfl, by decide, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl,rfl⟩⟩

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.entry_path
