import Proofs.QCloseARM64Properties

namespace Libp2p.QClose.ARM64

open MplexHeader (Span)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s q entry
    obtain ⟨t, run, result, memory, _⟩ := execute entry
    exact ⟨t, run, result, memory⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, pc, sp, live, registers, _⟩ := execute entry
    exact ⟨t, run, pc, sp, live, registers⟩
  · intro base s q entry
    obtain ⟨t, run, _, memory, _⟩ := execute entry
    exact ⟨t, run, trace_access entry,
      fun address frame queue => memory ▸ outside_final s q address frame queue,
      fun address => memory ▸ perm_final s q address⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, pc, _⟩ := execute entry
    refine ⟨t, run, pc, ?_, fun _ other => serial_unique other run⟩
    intro e belongs same
    rcases trace_range run belongs with wrapper | nested
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ nested)
  · intro base s q entry slots length _ safe
    obtain ⟨t, run, result, memory, _⟩ := execute entry
    exact ⟨t, run, memory, result, run.schedule slots length safe⟩
  · intro base s t q r first second state arg sp header
    obtain ⟨sf, left, _⟩ := execute first
    obtain ⟨tf, right, _⟩ := execute second
    exact ⟨sf, tf, left, right, public_trace state arg sp header⟩
  · intro base s q entry
    obtain ⟨t, run, result, memory, _, _, _, _, _, air⟩ := execute entry
    exact ⟨t, run, result, memory, air⟩
  · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro base s q entry
    obtain ⟨t, run, _⟩ := execute entry
    exact ⟨t, run, trace_length entry⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, _, _, _, _, trace, air⟩ := execute entry
    exact ⟨t, run, trace, air⟩

#print axioms equal

end Libp2p.QClose.ARM64
