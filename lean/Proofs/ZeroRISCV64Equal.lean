import Proofs.ZeroRISCV64Bounds
import Proofs.ZeroRISCV64Schedule
import Proofs.CopyRISCV64ScheduledCall

namespace Libp2p.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR memoryView memoryView_congr applyPeers applyPeers_regs
  applyPeers_nil memoryView_peers DataAccess)

private theorem execution {p base arg dst target inputs s}
    (entry : Entry p base arg dst target inputs s) :
    ∃ t, Serial base arg dst target p s t ∧
      LocalAccess p base inputs ⟨dst, (readJob p s arg).extent.toNat⟩
        (callSites (readJob p s arg)) (callAccess (readJob p s arg) arg dst) s t ∧
      Frame p ⟨dst, (readJob p s arg).extent.toNat⟩ s t ∧
      Status t (Expected p s arg dst).1 ∧ memoryView p t = (Expected p s arg dst).2 ∧
      (valid (readJob p s arg) = false → t.mem = s.mem) := by
  obtain ⟨t, path, frame, pc, status, mem⟩ := call entry.boundary entry.code entry.pc
    entry.argument entry.destination entry.stateAligned (entryReads entry) entry.link entry.even (entryRange entry)
  have first := path.path.run.firstReturn pc entry.outside
  refine ⟨t, ⟨first, path.trace⟩, path, frame, ?_, ?_, ?_⟩
  · unfold Status Expected
    rw [status]
    let j := readJob p s arg
    change (some (if valid j then (0 : BitVec 64) else 1)).map BitVec.toNat =
      some (reference (memoryView p s) dst.toNat j.toJob).1
    by_cases good : valid j = true
    · have yes := (valid_iff _).mp good
      simp [reference, good, show _ ∧ _ from yes]
    · have no : ¬ (j.toJob.offset ≤ j.toJob.extent ∧ j.toJob.count ≤ j.toJob.extent - j.toJob.offset) :=
        fun h => good ((valid_iff _).mpr h)
      simp [reference, good, no]
  · exact (memoryView_congr mem).trans (result_ref _ entry.boundary entry.isolated entry.stateFit
      entry.stateAligned (entryRange entry))
  · intro reject
    rw [mem, resultMemory, if_neg (by simp [reject])]

private theorem termination : TerminationClaim := by
  intro p base arg dst target inputs s entry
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
  · intro p base arg dst target inputs s entry
    obtain ⟨t, run, _, _, status, output, reject⟩ := execution entry
    exact ⟨t, run, status, output, reject⟩
  · intro p base arg dst target inputs s entry
    obtain ⟨t, run, _, frame, _⟩ := execution entry
    exact ⟨t, run, run.1.returned, frame.stable.1⟩
  · intro p base arg dst target inputs s entry
    obtain ⟨t, run, _⟩ := execution entry
    exact ⟨t, run, dataWithin entry, fun i _ => codeWithin entry.code.valid i⟩
  · exact termination
  · intro p base arg dst target inputs s entry groups size safe
    obtain ⟨t, run, path, frame, status, output, _⟩ := execution entry
    obtain ⟨events, closed, _, accesses⟩ := path.close run.1.returned entry.outside
    have runScheduled := closed.schedule [] groups size (by simp [SafeBatch]) safe
    refine ⟨applyPeers t groups.flatten, events, ?_, accesses, ⟨?_, ?_⟩, ?_, ?_⟩
    · simpa only [applyPeers_nil, List.nil_append] using runScheduled
    · rw [applyPeers_regs]
      exact run.1.returned
    · exact frame.stable.1.trans (kept_peers _ _)
    · unfold Status at status ⊢
      rwa [GPR.getPeers]
    · rw [memoryView_peers, output]
  · intro p base arg dst target inputs s u first second publicJob
    obtain ⟨t, run, _⟩ := execution first
    obtain ⟨v, run', _⟩ := execution second
    obtain ⟨e, observed, accesses⟩ := run.2
    obtain ⟨f, observed', accesses'⟩ := run'.2
    exact ⟨t, v, e, f, observed, observed', by rw [observed.pcs, observed'.pcs, publicJob],
      by rw [accesses, accesses', publicJob]⟩
  · intro p base arg dst target inputs s entry
    obtain ⟨t, run, _, frame, status, output, _⟩ := execution entry
    exact ⟨t, run, frame.stable.1, status, output⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro p base arg dst target inputs s entry
    obtain ⟨t, run, _, frame, _⟩ := execution entry
    exact ⟨t, run, ⟨run.1.returned, frame.stable.1⟩, frame⟩

#print axioms equal

end Libp2p.Zero.RISCV64
