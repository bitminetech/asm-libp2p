import Reference.ShellRoom

namespace Libp2p.TopicTidy

export Libp2p.ShellRoom (InBytes)

/-- The active topic has no retaining flags, subscribers, mesh members or fanout members. -/
abbrev releases (flags peers mesh fanout : BitVec 64) : Prop :=
  flags = 0#64 ∧ peers = 0#64 ∧ mesh = 0#64 ∧ fanout = 0#64

def reference (used flags peers mesh fanout : BitVec 64) : BitVec 64 :=
  if releases flags peers mesh fanout then 0 else used

/-- Architectural OR tests exactly the four independently specified empty fields. -/
theorem gate (flags peers mesh fanout : BitVec 64) :
    ((flags ||| peers) ||| mesh) ||| fanout = 0#64 ↔ releases flags peers mesh fanout := by
  simp only [releases, BitVec.or_eq_zero_iff, and_assoc]

theorem boundary_vectors :
    reference 1 0 0 0 0 = 0 ∧ reference 0 0 0 0 0 = 0 ∧
    reference 1 1 0 0 0 = 1 ∧ reference 1 2 0 0 0 = 1 ∧
    reference 1 4 0 0 0 = 1 ∧ reference 1 8 0 0 0 = 1 ∧
    reference 1 0 1 0 0 = 1 ∧ reference 1 0 0 1 0 = 1 ∧ reference 1 0 0 0 1 = 1 ∧
    reference 2 0x8000000000000000 0 0 0 = 2 := by decide

end Libp2p.TopicTidy
