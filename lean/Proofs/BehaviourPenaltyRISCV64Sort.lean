import Proofs.BehaviourPenaltyRISCV64AlignPath

noncomputable section
namespace Libp2p.BehaviourPenalty.RISCV64
open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem finish_special_path (s : ScalarState) (fuel : Nat)
    (special : s.read (.Regidx 31) ≠ 0) :
    runUntil 332 (fuel+1) 130 s = some ([130], s) := by
  let site := scalarSites[41]'(by decide +kernel)
  have fetch : siteAt 130 = some site := rfl
  have step : scalarStep site s = some (.offset
      (if s.read (.Regidx 31) != 0 then 332 else 134), s) := rfl
  rw [if_pos (bne_iff_ne.mpr special)] at step
  rw [runUntil_step (by decide) fetch step, runUntil_done]
  rfl

theorem sort_path (s : ScalarState) (fuel : Nat)
    (ordinary : s.read (.Regidx 31) = 0) :
    let e := s.read (.Regidx 15)
    let f := (s.read (.Regidx 14) <<< (12 : Nat)) >>> (12 : Nat)
    let exp := if e = 0 then 1 else e
    let sig := if e = 0 then f else f ||| (1#64 <<< (52 : Nat))
    let eCount := s.read (.Regidx 16)
    let mCount := s.read (.Regidx 17)
    let sign := s.read (.Regidx 13) >>> (63 : Nat)
    let swap := exp.toNat < eCount.toNat ∨ (exp = eCount ∧ sig.toNat < mCount.toNat)
    ∃ out path, runUntil 188 (fuel+20) 130 s = some (path,out) ∧ 332 ∉ path ∧
      out.read (.Regidx 15) = (if swap then eCount else exp) ∧
      out.read (.Regidx 16) = (if swap then exp else eCount) ∧
      out.read (.Regidx 6) = (if swap then mCount else sig) ∧
      out.read (.Regidx 17) = (if swap then sig else mCount) ∧
      out.read (.Regidx 28) = (if swap then 0 else sign) ∧
      out.read (.Regidx 7) = sign ∧ out.read (.Regidx 12) = s.read (.Regidx 12) := by
  dsimp only
  let e := s.read (.Regidx 15)
  let f := (s.read (.Regidx 14) <<< (12 : Nat)) >>> (12 : Nat)
  let mCount := s.read (.Regidx 17)
  let eCount := s.read (.Regidx 16)
  let sign := s.read (.Regidx 13) >>> (63 : Nat)
  let s1 := s.write (.Regidx 7) sign
  let s2 := s1.write (.Regidx 6) (s.read (.Regidx 14) <<< (12 : Nat))
  let s3 := s2.write (.Regidx 6) f
  let s4 := s3.write (.Regidx 5) 1
  let s5 := s4.write (.Regidx 5) (1#64 <<< (52 : Nat))
  let setSig := s5.write (.Regidx 6) (f ||| (1#64 <<< (52 : Nat)))
  let setExp := s3.write (.Regidx 15) 1
  let ordered (t : ScalarState) := t.write (.Regidx 28) (t.read (.Regidx 7))
  let a (t : ScalarState) := t.write (.Regidx 5) (t.read (.Regidx 15))
  let b (t : ScalarState) := (a t).write (.Regidx 15) (t.read (.Regidx 16))
  let c (t : ScalarState) := (b t).write (.Regidx 16) (t.read (.Regidx 15))
  let d (t : ScalarState) := (c t).write (.Regidx 5) (t.read (.Regidx 6))
  let x (t : ScalarState) := (d t).write (.Regidx 6) (t.read (.Regidx 17))
  let y (t : ScalarState) := (x t).write (.Regidx 17) (t.read (.Regidx 6))
  let finish (t : ScalarState) := (y t).write (.Regidx 28) 0
  let at130 := scalarSites[41]'(by decide +kernel)
  have fetch130 : siteAt 130 = some at130 := rfl
  have step130 : scalarStep at130 (s) = some (.offset (if s.read (.Regidx 31) != 0 then 332 else 134), s) := rfl
  let at134 := scalarSites[42]'(by decide +kernel)
  have fetch134 : siteAt 134 = some at134 := rfl
  have step134 : scalarStep at134 (s) = some (.offset 138, s1) := rfl
  let at138 := scalarSites[43]'(by decide +kernel)
  have fetch138 : siteAt 138 = some at138 := rfl
  have step138 : scalarStep at138 (s1) = some (.offset 142, s2) := rfl
  let at142 := scalarSites[44]'(by decide +kernel)
  have fetch142 : siteAt 142 = some at142 := rfl
  have step142 : scalarStep at142 (s2) = some (.offset 146, s3) := rfl
  let at146 := scalarSites[45]'(by decide +kernel)
  have fetch146 : siteAt 146 = some at146 := rfl
  have step146 : scalarStep at146 (s3) = some (.offset (if e == 0 then 158 else 148), s3) := rfl
  let at148 := scalarSites[46]'(by decide +kernel)
  have fetch148 : siteAt 148 = some at148 := rfl
  have step148 : scalarStep at148 (s3) = some (.offset 150, s4) := rfl
  let at150 := scalarSites[47]'(by decide +kernel)
  have fetch150 : siteAt 150 = some at150 := rfl
  have step150 : scalarStep at150 (s4) = some (.offset 152, s5) := rfl
  let at152 := scalarSites[48]'(by decide +kernel)
  have fetch152 : siteAt 152 = some at152 := rfl
  have step152 : scalarStep at152 (s5) = some (.offset 156, setSig) := rfl
  let at156 := scalarSites[49]'(by decide +kernel)
  have fetch156 : siteAt 156 = some at156 := rfl
  have step156 : scalarStep at156 (setSig) = some (.offset 160, setSig) := rfl
  let at158 := scalarSites[50]'(by decide +kernel)
  have fetch158 : siteAt 158 = some at158 := rfl
  have step158 : scalarStep at158 (s3) = some (.offset 160, setExp) := rfl
  let at160 := scalarSites[51]'(by decide +kernel)
  have fetch160 : siteAt 160 = some at160 := rfl
  have step160 (t : ScalarState) : scalarStep at160 (t) = some (.offset 162, ordered t) := by
    change some (StepTarget.offset 162, (t).write (.Regidx 28) (0#64 + (t).read (.Regidx 7))) = _
    rw [BitVec.zero_add] <;> rfl
  let at162 := scalarSites[52]'(by decide +kernel)
  have fetch162 : siteAt 162 = some at162 := rfl
  have step162 (t : ScalarState) : scalarStep at162 (t) = some (.offset (if zopz0zI_u (t.read (.Regidx 16)) (t.read (.Regidx 15)) then 188 else 166), t) := rfl
  let at166 := scalarSites[53]'(by decide +kernel)
  have fetch166 : siteAt 166 = some at166 := rfl
  have step166 (t : ScalarState) : scalarStep at166 (t) = some (.offset (if zopz0zI_u (t.read (.Regidx 15)) (t.read (.Regidx 16)) then 174 else 170), t) := rfl
  let at170 := scalarSites[54]'(by decide +kernel)
  have fetch170 : siteAt 170 = some at170 := rfl
  have step170 (t : ScalarState) : scalarStep at170 (t) = some (.offset (if zopz0zKzJ_u (t.read (.Regidx 6)) (t.read (.Regidx 17)) then 188 else 174), t) := rfl
  let at174 := scalarSites[55]'(by decide +kernel)
  have fetch174 : siteAt 174 = some at174 := rfl
  have step174 (t : ScalarState) : scalarStep at174 (t) = some (.offset 176, a t) := by
    change some (StepTarget.offset 176, (t).write (.Regidx 5) (0#64 + (t).read (.Regidx 15))) = _
    rw [BitVec.zero_add] <;> rfl
  let at176 := scalarSites[56]'(by decide +kernel)
  have fetch176 : siteAt 176 = some at176 := rfl
  have step176 (t : ScalarState) : scalarStep at176 (a t) = some (.offset 178, b t) := by
    change some (StepTarget.offset 178, (a t).write (.Regidx 15) (0#64 + (a t).read (.Regidx 16))) = _
    rw [BitVec.zero_add] <;> rfl
  let at178 := scalarSites[57]'(by decide +kernel)
  have fetch178 : siteAt 178 = some at178 := rfl
  have step178 (t : ScalarState) : scalarStep at178 (b t) = some (.offset 180, c t) := by
    change some (StepTarget.offset 180, (b t).write (.Regidx 16) (0#64 + (b t).read (.Regidx 5))) = _
    rw [BitVec.zero_add] <;> rfl
  let at180 := scalarSites[58]'(by decide +kernel)
  have fetch180 : siteAt 180 = some at180 := rfl
  have step180 (t : ScalarState) : scalarStep at180 (c t) = some (.offset 182, d t) := by
    change some (StepTarget.offset 182, (c t).write (.Regidx 5) (0#64 + (c t).read (.Regidx 6))) = _
    rw [BitVec.zero_add] <;> rfl
  let at182 := scalarSites[59]'(by decide +kernel)
  have fetch182 : siteAt 182 = some at182 := rfl
  have step182 (t : ScalarState) : scalarStep at182 (d t) = some (.offset 184, x t) := by
    change some (StepTarget.offset 184, (d t).write (.Regidx 6) (0#64 + (d t).read (.Regidx 17))) = _
    rw [BitVec.zero_add] <;> rfl
  let at184 := scalarSites[60]'(by decide +kernel)
  have fetch184 : siteAt 184 = some at184 := rfl
  have step184 (t : ScalarState) : scalarStep at184 (x t) = some (.offset 186, y t) := by
    change some (StepTarget.offset 186, (x t).write (.Regidx 17) (0#64 + (x t).read (.Regidx 5))) = _
    rw [BitVec.zero_add] <;> rfl
  let at186 := scalarSites[61]'(by decide +kernel)
  have fetch186 : siteAt 186 = some at186 := rfl
  have step186 (t : ScalarState) : scalarStep at186 (y t) = some (.offset 188, finish t) := rfl

  have swapped (t : ScalarState) (k : Nat) :
      runUntil 188 (k+7) 174 t = some ([174,176,178,180,182,184,186], finish t) := by
    rw [runUntil_step (by decide) fetch174 (step174 t), runUntil_step (by decide) fetch176 (step176 t),
      runUntil_step (by decide) fetch178 (step178 t), runUntil_step (by decide) fetch180 (step180 t),
      runUntil_step (by decide) fetch182 (step182 t), runUntil_step (by decide) fetch184 (step184 t),
      runUntil_step (by decide) fetch186 (step186 t), runUntil_done]
    rfl
  have partition (t : ScalarState) (k : Nat) :
     let e := t.read (.Regidx 15)
     let f := t.read (.Regidx 6)
     let ec := t.read (.Regidx 16)
     let mc := t.read (.Regidx 17)
     let swap := e.toNat < ec.toNat ∨ (e = ec ∧ f.toNat < mc.toNat)
     ∃ path, runUntil 188 (k+11) 160 t = some (path, if swap then finish (ordered t) else ordered t) ∧
       332 ∉ path := by
    dsimp only
    let o := ordered t
    let a := t.read (.Regidx 15)
    let b := t.read (.Regidx 16)
    let f := t.read (.Regidx 6)
    let g := t.read (.Regidx 17)
    change ∃ path, runUntil 188 (k+11) 160 t =
      some (path, if a.toNat < b.toNat ∨ (a = b ∧ f.toNat < g.toNat) then finish o else o) ∧ 332 ∉ path
    have hi := step162 o
    have lo := step166 o
    have sig := step170 o
    change scalarStep at162 o = some (.offset (if zopz0zI_u b a then 188 else 166), o) at hi
    change scalarStep at166 o = some (.offset (if zopz0zI_u a b then 174 else 170), o) at lo
    change scalarStep at170 o = some (.offset (if zopz0zKzJ_u f g then 188 else 174), o) at sig
    rw [runUntil_step (by decide) fetch160 (step160 t)]
    by_cases large : b.toNat < a.toNat
    · have no : ¬(a.toNat < b.toNat ∨ (a = b ∧ f.toNat < g.toNat)) := by
        rintro (h | ⟨same, _⟩)
        · omega
        · exact (Nat.ne_of_lt large) (congrArg BitVec.toNat same.symm)
      rw [if_pos ((lessWord _ _).mpr large)] at hi
      rw [if_neg no]
      exact ⟨_, by rw [runUntil_step (by decide) fetch162 hi, runUntil_done]; rfl, by decide⟩
    · rw [if_neg (fun h => large ((lessWord _ _).mp h))] at hi
      rw [runUntil_step (by decide) fetch162 hi]
      by_cases small : a.toNat < b.toNat
      · rw [if_pos ((lessWord _ _).mpr small)] at lo
        rw [if_pos (Or.inl small), runUntil_step (by decide) fetch166 lo, swapped]
        exact ⟨_, rfl, by decide⟩
      · rw [if_neg (fun h => small ((lessWord _ _).mp h))] at lo
        rw [runUntil_step (by decide) fetch166 lo]
        have same : a = b := BitVec.eq_of_toNat_eq (by omega)
        by_cases enough : g.toNat ≤ f.toNat
        · have no : ¬(a.toNat < b.toNat ∨ (a = b ∧ f.toNat < g.toNat)) := by omega
          rw [if_pos ((lessEqualWord _ _).mpr enough)] at sig
          rw [if_neg no, runUntil_step (by decide) fetch170 sig, runUntil_done]
          exact ⟨_, rfl, by decide⟩
        · rw [if_neg (fun h => enough ((lessEqualWord _ _).mp h))] at sig
          rw [if_pos (Or.inr ⟨same, by omega⟩), runUntil_step (by decide) fetch170 sig, swapped]
          exact ⟨_, rfl, by decide⟩
  rw [if_neg (fun h => (bne_iff_ne.mp h) ordinary)] at step130
  rw [runUntil_step (by decide) fetch130 step130, runUntil_step (by decide) fetch134 step134,
    runUntil_step (by decide) fetch138 step138, runUntil_step (by decide) fetch142 step142]
  by_cases zero : e = 0
  · rw [if_pos (beq_iff_eq.mpr zero)] at step146
    simp only [show s.read (.Regidx 15) = e from rfl, if_pos zero]
    obtain ⟨tail, htail, notThere⟩ := partition setExp (fuel+3)
    rw [runUntil_step (by decide) fetch146 step146,
      runUntil_step (by decide) fetch158 step158,
      htail]
    by_cases hx : (1:Word).toNat < eCount.toNat ∨ ((1:Word) = eCount ∧ f.toNat < mCount.toNat)
    · refine ⟨finish (ordered setExp), [130, 134, 138, 142, 146, 158] ++ tail, ?_, by simpa using notThere,
        ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · exact congrArg (fun t : ScalarState => some ([130, 134, 138, 142, 146, 158] ++ tail, t)) (if_pos hx)
      all_goals exact (if_pos hx).symm
    · refine ⟨ordered setExp, [130, 134, 138, 142, 146, 158] ++ tail, ?_, by simpa using notThere,
        ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · exact congrArg (fun t : ScalarState => some ([130, 134, 138, 142, 146, 158] ++ tail, t)) (if_neg hx)
      all_goals exact (if_neg hx).symm
  · rw [if_neg (fun h => zero (beq_iff_eq.mp h))] at step146
    simp only [show s.read (.Regidx 15) = e from rfl, if_neg zero]
    obtain ⟨tail, htail, notThere⟩ := partition setSig (fuel+0)
    rw [runUntil_step (by decide) fetch146 step146,
      runUntil_step (by decide) fetch148 step148, runUntil_step (by decide) fetch150 step150, runUntil_step (by decide) fetch152 step152, runUntil_step (by decide) fetch156 step156,
      htail]
    by_cases hx : e.toNat < eCount.toNat ∨ (e = eCount ∧ (f ||| (1#64 <<< (52 : Nat))).toNat < mCount.toNat)
    · refine ⟨finish (ordered setSig), [130, 134, 138, 142, 146, 148, 150, 152, 156] ++ tail, ?_, by simpa using notThere,
        ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · exact congrArg (fun t : ScalarState => some ([130, 134, 138, 142, 146, 148, 150, 152, 156] ++ tail, t)) (if_pos hx)
      all_goals exact (if_pos hx).symm
    · refine ⟨ordered setSig, [130, 134, 138, 142, 146, 148, 150, 152, 156] ++ tail, ?_, by simpa using notThere,
        ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
      · exact congrArg (fun t : ScalarState => some ([130, 134, 138, 142, 146, 148, 150, 152, 156] ++ tail, t)) (if_neg hx)
      all_goals exact (if_neg hx).symm

end Libp2p.BehaviourPenalty.RISCV64
#print axioms Libp2p.BehaviourPenalty.RISCV64.finish_special_path
#print axioms Libp2p.BehaviourPenalty.RISCV64.sort_path
