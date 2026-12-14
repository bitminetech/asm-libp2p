import Proofs.QAckedX86_64Concurrency
import Proofs.QAckedX86_64Properties
import Proofs.QAckedX86_64Footprint

namespace Libp2p.QAcked.X86_64

open X86

variable [placement : Placement]

omit placement in
private theorem length_bound (q : QStreamOf.Lookup) : (QStreamOf.X86_64.path q).length ≤ 20 := by
  unfold QStreamOf.X86_64.path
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
    obtain ⟨f, run, _, _, _, ok, mem, _⟩ := serial entry
    exact ⟨f, run, ok, mem⟩
  · intro base s q entry
    obtain ⟨f, run, pc, sp, live, _, _, _, _, saved⟩ := serial entry
    exact ⟨f, run, pc, sp, live, saved⟩
  · intro base s q entry
    obtain ⟨f, run, _, _, _, _, mem, _⟩ := serial entry
    refine ⟨f, run, ?_, fun _ member _ _ _ seen => footprint member seen⟩
    intro a stack flight
    rw [mem]
    exact reference_outside base s q a stack flight
  · intro base s q entry
    obtain ⟨f, run, pc, _⟩ := serial entry
    refine ⟨f, run, pc, ?_, fun _ other => deterministic entry.codeSeparate other run⟩
    intro event seen same
    rcases retire_pc run seen with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s q entry slots size code data
    obtain ⟨f, run, _, _, _, _, mem, _⟩ := serial entry
    exact ⟨f, run, mem, run.schedule slots size (fun w seen => (code w seen).2) data⟩
  · intro base s t q es et state args stack
    obtain ⟨f, left, _⟩ := serial es
    obtain ⟨g, right, _⟩ := serial et
    exact ⟨f, g, left, right, public_trace base s t q state args stack⟩
  · intro base s q entry
    obtain ⟨f, run, _, _, _, ok, mem, ambient, _⟩ := serial entry
    exact ⟨f, run, ok, mem, ambient⟩
  · refine ⟨rfl, rfl, ?_⟩
    intro base s q entry
    obtain ⟨f, run, _⟩ := serial entry
    refine ⟨f, run, ?_, length_bound q⟩
    by_cases miss : q.result = 0 <;>
      simp [fullTrace, setupTrace, lookupTrace, finishTrace, QStreamOf.X86_64.callTrace, miss] <;> omega
  · intro base s q entry
    obtain ⟨f, run, _, _, live, _, _, ambient, oracle, _⟩ := serial entry
    exact ⟨f, run, live, oracle, ambient⟩

omit placement in
theorem placement_equal : PlacementClaim := fun p => @placed_equal p

omit placement in
theorem equal : Discv5.Baseline.Equal requirements := placement_equal fixedPlacement

#print axioms equal
#print axioms placement_equal

end Libp2p.QAcked.X86_64
