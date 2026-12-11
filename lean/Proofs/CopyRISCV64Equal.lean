import Proofs.CopyRISCV64ScheduledCall
import Requirements.CopyRISCV64Equal

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem serial {p base arg src dst target inputs s}
    (entry : Entry p base arg src dst target inputs s) :
    ∃ t, Serial base arg src dst target p s t ∧
      Frame p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ s t ∧
      Status t (Expected p s arg src dst).1 ∧ memoryView p t = (Expected p s arg src dst).2 := by
  obtain ⟨t, first, path, frame, status, output⟩ :=
    invoke_reference entry.boundary entry.code entry.pc entry.argument entry.source entry.destination
      entry.layout entry.descriptor entry.descriptorValid entry.descriptorAligned entry.sourceInput
      entry.stateInput entry.isolated entry.link entry.even entry.outside
  exact ⟨t, ⟨first, path.trace⟩, frame, status, output⟩

private theorem termination : TerminationClaim := by
  intro p base arg src dst target inputs s entry
  obtain ⟨t, run, _, _, _⟩ := serial entry
  exact ⟨t, run, run.1.returned, callTrace_length _ _ _⟩

theorem equal : Equal requirements := by
  constructor
  · intro p base arg src dst target inputs s entry
    obtain ⟨t, run, _, status, output⟩ := serial entry
    refine ⟨t, run, status, output, fun rejected => output.trans ?_⟩
    exact congrArg Prod.snd (rejected_unchanged _ _ _ _ rejected)
  · intro p base arg src dst target inputs s entry
    obtain ⟨t, run, frame, _, _⟩ := serial entry
    exact ⟨t, run, run.1.returned, frame.stable.1⟩
  · intro p base arg src dst target inputs s entry
    obtain ⟨t, run, _, _, _⟩ := serial entry
    exact ⟨t, run, callAccess_within entry.layout
      (descriptorSpans entry.descriptor entry.descriptorValid entry.descriptorAligned)
      entry.sourceInput entry.stateInput, fun i _ => site_exec_footprint entry.code.valid i⟩
  · exact termination
  · intro p base arg src dst target inputs s entry groups size safe
    obtain ⟨t, events, run, accesses, pc, kept, status, output⟩ :=
      invoke_scheduled entry.boundary entry.code entry.pc entry.argument entry.source entry.destination
        entry.layout entry.descriptor entry.descriptorValid entry.descriptorAligned entry.sourceInput
        entry.stateInput entry.isolated entry.link entry.even entry.outside groups size safe
    exact ⟨t, events, run, accesses, ⟨pc, kept⟩, status, output⟩
  · intro p base arg src dst target inputs s u first second publicJob
    obtain ⟨t, run, _, _, _⟩ := serial first
    obtain ⟨v, run', _, _, _⟩ := serial second
    obtain ⟨e, observed, accesses⟩ := run.2
    obtain ⟨f, observed', accesses'⟩ := run'.2
    exact ⟨t, v, e, f, observed, observed', by rw [observed.pcs, observed'.pcs, publicJob],
      by rw [accesses, accesses', publicJob]⟩
  · intro p base arg src dst target inputs s entry
    obtain ⟨t, run, frame, status, output⟩ := serial entry
    exact ⟨t, run, frame.stable.1, status, output⟩
  · exact ⟨by decide +kernel, termination⟩
  · intro p base arg src dst target inputs s entry
    obtain ⟨t, run, frame, _, _⟩ := serial entry
    exact ⟨t, run, ⟨run.1.returned, frame.stable.1⟩, frame⟩

#print axioms equal

end Libp2p.Copy.RISCV64
