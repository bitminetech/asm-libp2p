import Proofs.QAckedARM64Concurrency
import Proofs.QAckedARM64Footprint

namespace Libp2p.QAcked.ARM64

open Arm64

variable [placement : Placement]

omit placement in
private theorem length_bound (q : QStreamOf.Lookup) : (QStreamOf.ARM64.path q).length ≤ 23 := by
  unfold QStreamOf.ARM64.path
  split
  · split
    · split
      · split <;> decide
      · decide
    · decide
  · decide

theorem placed_equal : Discv5.Baseline.Equal placedRequirements := by
  constructor
  · intro base s q entry
    obtain ⟨f, run, mem, ok, _⟩ := serial entry
    exact ⟨f, run, ok, mem⟩
  · intro base s q entry
    obtain ⟨f, run, _, _, pc, sp, status, regs, _⟩ := serial entry
    exact ⟨f, run, pc, sp, status, regs⟩
  · intro base s q entry
    obtain ⟨f, run, mem, _⟩ := serial entry
    refine ⟨f, run, ?_, ?_, fun _ member _ _ _ seen => footprint member seen⟩
    · intro a stack flight
      rw [mem]
      exact reference_outside s q a stack flight
    · intro a
      rw [mem]
      exact reference_perm s q a
  · intro base s q entry
    obtain ⟨f, run, _, _, pc, _⟩ := serial entry
    refine ⟨f, run, pc, ?_, fun _ other => deterministic entry.codeSeparate other run⟩
    intro event seen same
    rcases retire_pc run seen with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s q entry slots size _ apart
    obtain ⟨f, run, mem, _⟩ := serial entry
    exact ⟨f, run, mem, run.schedule slots size apart⟩
  · intro base s t q es et state args stack
    obtain ⟨f, left, _⟩ := serial es
    obtain ⟨g, right, _⟩ := serial et
    exact ⟨f, g, left, right, public_trace base s t q state args stack⟩
  · intro base s q entry
    obtain ⟨f, run, mem, ok, _, _, _, _, _, ambient⟩ := serial entry
    exact ⟨f, run, ok, mem, ambient⟩
  · refine ⟨rfl, rfl, ?_⟩
    intro base s q entry
    obtain ⟨f, run, _⟩ := serial entry
    refine ⟨f, run, ?_, length_bound q⟩
    by_cases miss : q.result = 0 <;>
      simp [fullTrace, setupTrace, lookupTrace, finishTrace, miss, Nat.add_comm] <;> omega
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, _, _, trace, ambient⟩ := serial entry
    exact ⟨f, run, trace, ambient⟩

omit placement in
theorem placement_equal : PlacementClaim := fun p => @placed_equal p

omit placement in
theorem equal : Discv5.Baseline.Equal requirements := placement_equal fixedPlacement

#print axioms equal
#print axioms placement_equal

end Libp2p.QAcked.ARM64
