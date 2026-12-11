namespace Libp2p.Copy

abbrev Byte := UInt8
abbrev Memory := Nat → Byte

abbrev Within (p extent address : Nat) : Prop :=
  p ≤ address ∧ address < p + extent

abbrev ForwardSafe (source destination count : Nat) : Prop :=
  destination ≤ source ∨ source + count ≤ destination

def snapshot (before : Memory) (source count : Nat) : List Byte :=
  (List.range count).map (fun index => before (source + index))

def reference (before : Memory) (source destination count : Nat) : Memory :=
  fun address =>
    if Within destination count address then before (source + (address - destination))
    else before address

end Libp2p.Copy

namespace Libp2p.Copy

/-- The six little-endian words of the aligned job descriptor. -/
structure Job where
  mode : Nat
  sourceExtent : Nat
  stateExtent : Nat
  sourceOffset : Nat
  destinationOffset : Nat
  count : Nat

structure Range where
  source : Nat
  destination : Nat
  count : Nat

def withinExtent (offset count extent : Nat) : Bool :=
  decide (offset ≤ extent ∧ count ≤ extent - offset)

def validMode (job : Job) : Bool :=
  decide (job.mode = 0 ∨ job.mode = 1 ∧ job.sourceExtent = 0 ∧
    (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset))

def resolve (job : Job) (source state : Nat) : Option Range := do
  if !withinExtent job.destinationOffset job.count job.stateExtent then none
  else if job.mode = 0 then
    if withinExtent job.sourceOffset job.count job.sourceExtent then
      some ⟨source + job.sourceOffset, state + job.destinationOffset, job.count⟩
    else none
  else if job.mode = 1 ∧ job.sourceExtent = 0 ∧
      (job.destinationOffset ≤ job.sourceOffset ∨ job.sourceOffset + job.count ≤ job.destinationOffset) then
    if withinExtent job.sourceOffset job.count job.stateExtent then
      some ⟨state + job.sourceOffset, state + job.destinationOffset, job.count⟩
    else none
  else none

def failureStatus (job : Job) : Nat :=
  if !withinExtent job.destinationOffset job.count job.stateExtent then 1
  else if !validMode job then 6
  else 1

def runJob (memory : Memory) (job : Job) (source state : Nat) : Nat × Memory :=
  match resolve job source state with
  | none => (failureStatus job, memory)
  | some range => (0, reference memory range.source range.destination range.count)

end Libp2p.Copy
