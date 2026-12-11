import Proofs.ByteEqualityRISCV64Bounds

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline
open Libp2p.Copy.RISCV64 (GPR applyPeers applyPeers_regs applyPeers_nil)

private theorem execution {p base job left right out target inputs s}
    (entry : Entry p base job left right out target inputs s) :
    ∃ t, Serial p base job left right out target s t ∧
      LocalLog p base inputs ⟨out, 8⟩ (callSites (readJob p s job))
        (callEvents base job left right out (readJob p s job)) s t ∧
      Frame p ⟨out, 8⟩ s t ∧ Result p job left right out s t ∧
      ((outcome p s job left right).isSome = true → Cleared t) := by
  obtain ⟨t, log, frame, returned, status, mem⟩ := call entry.boundary entry.code entry.pc entry.link
    entry.even entry.jobArgument entry.leftArgument entry.rightArgument entry.outputArgument
    (entryReads entry) (outputSpan entry.outputFits) entry.outputAligned (entryRange entry)
  have first := log.localRun.run.firstReturn returned entry.outside
  refine ⟨t, ⟨first, log.observed⟩, log, frame, ?_, ?_⟩
  · unfold Result outcome
    by_cases valid : (readJob p s job).toJob.Valid
    · rw [outcome_good valid]
      rw [if_pos valid] at status mem
      refine ⟨status, ?_⟩
      exact mem.1.trans (by simp [expectedMemory])
    · rw [outcome_bad valid]
      rw [if_neg valid] at status mem
      exact ⟨status, mem⟩
  · unfold outcome
    by_cases valid : (readJob p s job).toJob.Valid
    · rw [if_pos valid] at mem
      exact fun _ => mem.2
    · rw [outcome_bad valid]
      simp

private theorem termination : TerminationClaim := by
  intro p base job left right out target inputs s entry
  obtain ⟨t, run, _⟩ := execution entry
  exact ⟨t, run, run.1.returned, callLength _⟩

private theorem kept_peers (s : Machine) (peers : List Peer) : Kept s (applyPeers s peers) := by
  induction peers generalizing s with
  | nil => exact Kept.refl _
  | cons peer tail ih =>
    rw [Libp2p.Copy.RISCV64.applyPeers_cons]
    exact (show Kept s (Libp2p.Copy.RISCV64.applyPeer s peer) from
      ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩).trans (ih _)

theorem equal : Equal requirements := by
  constructor
  · intro p base job left right out target inputs s entry
    obtain ⟨t, run, _, _, result, _⟩ := execution entry
    exact ⟨t, run, result⟩
  · intro p base job left right out target inputs s entry
    obtain ⟨t, run, _, frame, _⟩ := execution entry
    exact ⟨t, run, run.1.returned, frame.stable.1⟩
  · intro p base job left right out target inputs s entry
    obtain ⟨t, run, _⟩ := execution entry
    exact ⟨t, run, dataWithin entry, fun i _ => codeWithin entry.code.valid i⟩
  · exact termination
  · intro p base job left right out target inputs s entry descriptor groups size safe
    obtain ⟨t, run, log, frame, result, _⟩ := execution entry
    obtain ⟨events, closed, observed⟩ := log.localRun.close (run.1.returned) entry.outside
    have same := (observed.unique log.observed).1
    have scheduled := closed.schedule [] groups size (by simp [SafeBatch]) safe
    refine ⟨t, run, ?_, ⟨?_, frame.stable.1.trans (kept_peers _ _)⟩, result⟩
    · simpa only [applyPeers_nil, List.nil_append, same] using scheduled
    · rw [applyPeers_regs]
      exact run.1.returned
  · intro p base job left right out target inputs s u first second geometry
    obtain ⟨t, run, _⟩ := execution first
    obtain ⟨v, run', _⟩ := execution second
    exact ⟨t, v, _, run.2, by simpa only [geometry] using run'.2⟩
  · intro p base job left right out target inputs s entry
    obtain ⟨t, run, _, frame, result, clear⟩ := execution entry
    exact ⟨t, run, frame.stable.1, result, clear⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro p base job left right out target inputs s entry
    obtain ⟨t, run, _, frame, _⟩ := execution entry
    exact ⟨t, run, ⟨run.1.returned, frame.stable.1⟩, frame⟩

#print axioms equal

end Libp2p.ByteEquality.RISCV64
