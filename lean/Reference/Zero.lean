namespace Libp2p.Zero

abbrev Memory := Nat → UInt8

/-- Portable little-endian descriptor of the selected state subrange. -/
structure Job where
  extent : Nat
  offset : Nat
  count : Nat

def Fits (job : Job) : Prop := job.offset ≤ job.extent ∧ job.count ≤ job.extent - job.offset

def overwrite (before : Memory) (start count : Nat) : Memory :=
  fun address => if start ≤ address ∧ address < start + count then 0 else before address

/-- Reject an invalid logical extent before changing state. -/
def reference (before : Memory) (state : Nat) (job : Job) : Nat × Memory :=
  if job.offset ≤ job.extent ∧ job.count ≤ job.extent - job.offset then
    (0, overwrite before (state + job.offset) job.count)
  else
    (1, before)

end Libp2p.Zero
