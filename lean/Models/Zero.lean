import Reference.Zero

namespace Libp2p.Zero

structure WordJob where
  extent : BitVec 64
  offset : BitVec 64
  count : BitVec 64

def WordJob.toJob (job : WordJob) : Job :=
  ⟨job.extent.toNat, job.offset.toNat, job.count.toNat⟩

def valid (job : WordJob) : Bool :=
  decide (job.offset ≤ job.extent) && decide (job.count ≤ job.extent - job.offset)

/-- Each iteration writes one complete, already authorized store. -/
def stores (memory : Memory) (width : Nat) : Nat → Nat → Memory
  | 0, _ => memory
  | n + 1, start =>
      stores (overwrite memory start width) width n (start + width)

def writeTrace (width : Nat) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n + 1, start => (start, width) :: writeTrace width n (start + width)

def wordCount (job : Job) : Nat :=
  if job.offset % 8 = 0 then job.count / 8 else 0

end Libp2p.Zero
