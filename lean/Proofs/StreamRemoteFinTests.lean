import Proofs.StreamRemoteFinReference
namespace Libp2p.StreamRemoteFin
variable {q : Request}

theorem statusEq (q : Request) : status q = if ¬closed q ∧ needEOF q ∧ ¬fits q then 1 else 0 := by
  have o := outcome q
  split
  · exact o.1.mpr (by assumption)
  · rcases o.2.1 with h|h
    · exact h
    exact False.elim (by apply ‹¬(_ ∧ _ ∧ _)›;exact o.1.mp h)

theorem sentTest (q : Request) : (remote q &&& 16#64 = 0) ↔ ¬sent q := by
  have same : remote q &&& 16#64 = q.flags &&& 16#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [remote,BitVec.getLsbD_and,BitVec.getLsbD_or]
    have dis : ((64#64).getLsbD i && (16#64).getLsbD i) = false := by
      rw [← BitVec.getLsbD_and]
      change (0#64).getLsbD i = false; simp
    cases a : q.flags.getLsbD i <;> simp [dis]
  simp [same,sent]

theorem reportTest (q : Request) : (marked q &&& 128#64 = 0) ↔ ¬reported q := by
  have same : marked q &&& 128#64 = q.flags &&& 128#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have d : ((64#64).getLsbD i && (128#64).getLsbD i) = false := by
      rw [← BitVec.getLsbD_and]
      change (0#64).getLsbD i = false; simp
    have g : ((256#64).getLsbD i && (128#64).getLsbD i) = false := by
      rw [← BitVec.getLsbD_and]
      change (0#64).getLsbD i = false; simp
    unfold marked
    split <;> simp only [remote,BitVec.getLsbD_and,BitVec.getLsbD_or]
    all_goals cases a : q.flags.getLsbD i <;> cases b : (128#64).getLsbD i <;> simp_all
  simp [same,reported]

theorem sentBit (q : Request) : (remote q)[4] = decide (sent q) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (flag4 _).symm.trans (not_congr (sentTest q) |>.trans (show ¬¬_ ↔ _ from Classical.not_not))

theorem reportBit (q : Request) : (marked q)[7] = decide (reported q) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (flag7 _).symm.trans (not_congr (reportTest q) |>.trans (show ¬¬_ ↔ _ from Classical.not_not))

theorem closedBit (q : Request) : q.flags[6] = decide (closed q) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];exact (flag6 _).symm

theorem mirrorTest (q : Request) : 1 < q.kind.toNat ↔ ¬mirror q := by
  simp [mirror,BitVec.lt_def];omega

theorem roomTest (v : Valid q) : (word (room q)).toNat < 24 ↔ ¬fits q := by
  rw [← enough v,(show ¬¬_ ↔ _ from Classical.not_not)];rfl

end Libp2p.StreamRemoteFin
