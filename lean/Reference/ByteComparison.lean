import Reference.ByteEquality

namespace Libp2p.ByteComparison

/-- The first five words give the two spans and the left length. The final
word gives the right length independently. -/
structure Job extends ByteEquality.Job where
  rightLength : Nat
  deriving DecidableEq

def Job.Valid (job : Job) : Prop :=
  job.leftOffset + job.count ≤ job.leftExtent ∧
  job.rightOffset + job.rightLength ≤ job.rightExtent

instance (job : Job) : Decidable job.Valid := by
  unfold Job.Valid
  infer_instance

/-- Compare both independently bounded byte strings. Invalid geometry has no
result. Valid strings of different lengths compare unequal without reading
either payload. -/
def evaluate (job : Job) (left right : ByteArray)
    (leftSize : left.size = job.leftExtent) (rightSize : right.size = job.rightExtent) :
    Option Bool :=
  if h : job.Valid then
    if lengthEq : job.count = job.rightLength then
      some (decide (EthLib.Base.readBytes left job.leftOffset job.count
        (leftSize ▸ h.1) = EthLib.Base.readBytes right job.rightOffset job.count
        (lengthEq.symm ▸ (rightSize ▸ h.2))))
    else some false
  else none

theorem evaluate_equal_lengths (job : Job) (left right : ByteArray)
    (leftSize : left.size = job.leftExtent) (rightSize : right.size = job.rightExtent)
    (h : job.count = job.rightLength) :
    evaluate job left right leftSize rightSize =
      ByteEquality.evaluate job.toJob left right leftSize rightSize := by
  cases job with
  | mk toJob rightLength =>
    change toJob.count = rightLength at h
    subst rightLength
    simp [evaluate, Job.Valid, ByteEquality.evaluate, ByteEquality.Job.Valid]

end Libp2p.ByteComparison
