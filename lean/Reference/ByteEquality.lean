import EthLib.Base.Bytes

namespace Libp2p.ByteEquality

/-- The portable job's five unsigned 64-bit words, interpreted as naturals. -/
structure Job where
  leftExtent : Nat
  leftOffset : Nat
  rightExtent : Nat
  rightOffset : Nat
  count : Nat
  deriving DecidableEq

def Job.Valid (job : Job) : Prop :=
  job.leftOffset + job.count ≤ job.leftExtent ∧
  job.rightOffset + job.count ≤ job.rightExtent

instance (job : Job) : Decidable job.Valid := by
  unfold Job.Valid
  infer_instance

/-- Compare exactly the slices selected by the job through EthLib's pinned
byte reader. The bytes supplied here represent the actual accessible spans. -/
def evaluate (job : Job) (left right : ByteArray)
    (leftSize : left.size = job.leftExtent) (rightSize : right.size = job.rightExtent) :
    Option Bool :=
  if h : job.Valid then
    some (decide (EthLib.Base.readBytes left job.leftOffset job.count
      (leftSize ▸ h.1) = EthLib.Base.readBytes right job.rightOffset job.count
      (rightSize ▸ h.2)))
  else none

end Libp2p.ByteEquality
