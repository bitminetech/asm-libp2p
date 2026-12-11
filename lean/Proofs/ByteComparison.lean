import Reference.ByteComparison
import Proofs.ByteEquality

namespace Libp2p.ByteComparison

theorem valid_iff_subtract (job : Job) :
    job.Valid ↔ job.leftOffset ≤ job.leftExtent ∧
      job.count ≤ job.leftExtent - job.leftOffset ∧
      job.rightOffset ≤ job.rightExtent ∧
      job.rightLength ≤ job.rightExtent - job.rightOffset := by
  unfold Job.Valid
  omega

theorem evaluate_different_lengths (job : Job) (left right : ByteArray)
    (leftSize : left.size = job.leftExtent) (rightSize : right.size = job.rightExtent)
    (h : job.count ≠ job.rightLength) :
    evaluate job left right leftSize rightSize = if job.Valid then some false else none := by
  unfold evaluate
  split <;> simp_all

theorem evaluate_empty (job : Job) (left right : ByteArray)
    (leftSize : left.size = job.leftExtent) (rightSize : right.size = job.rightExtent)
    (h : job.Valid) (leftEmpty : job.count = 0) (rightEmpty : job.rightLength = 0) :
    evaluate job left right leftSize rightSize = some true := by
  have lengths : job.count = job.rightLength := leftEmpty.trans rightEmpty.symm
  rw [evaluate_equal_lengths job left right leftSize rightSize lengths]
  have valid : job.toJob.Valid := by
    exact ⟨h.1, lengths.symm ▸ h.2⟩
  unfold ByteEquality.evaluate
  rw [dif_pos valid]
  have equal := (ByteEquality.readBytes_eq_iff left right job.leftOffset job.rightOffset job.count
    (leftSize ▸ valid.1) (rightSize ▸ valid.2)).mpr (by simp [leftEmpty])
  simp [equal]

#print axioms evaluate_different_lengths
#print axioms evaluate_empty

end Libp2p.ByteComparison
