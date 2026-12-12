import Proofs.QCloseX86_64Effects

namespace Libp2p.QClose.X86_64

open X86

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s q entry
    obtain ⟨t, run, _, _, _, status, memory⟩ := serial entry
    exact ⟨t, run, status, memory⟩
  · intro base s q entry
    obtain ⟨t, run, pc, live, sp, _, _, kept⟩ := serial_kept entry
    exact ⟨t, run, pc, sp, live, kept.2.2⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, _, _, memory⟩ := serial entry
    exact ⟨t, run, trace_access entry, fun a outside => memory ▸ final_frame entry a outside⟩
  · intro base s q entry
    obtain ⟨t, run, pc, _⟩ := serial entry
    refine ⟨t, run, pc, ?_, fun other steps => serial_unique steps run⟩
    intro event belongs same
    rcases trace_in_code run event belongs with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s q entry slots length code data
    obtain ⟨t, run, _, _, _, status, memory⟩ := serial entry
    exact ⟨t, run, memory, status, run.schedule slots length
      (fun w member => ⟨(code w member).2, data w member⟩)⟩
  · intro base s t q r first second state input stack header
    obtain ⟨sf, left, _⟩ := serial first
    obtain ⟨tf, right, _⟩ := serial second
    exact ⟨sf, tf, left, right, public_trace state input stack header⟩
  · intro base s q entry
    obtain ⟨t, run, _, _, _, status, memory, kept⟩ := serial_kept entry
    exact ⟨t, run, status, memory, kept.2.1⟩
  · refine ⟨by decide +kernel, by decide +kernel, ?_⟩
    intro base s q entry
    obtain ⟨t, run, _⟩ := serial entry
    exact ⟨t, run, full_length entry⟩
  · intro base s q entry
    obtain ⟨t, run, _, live, _, _, _, kept⟩ := serial_kept entry
    exact ⟨t, run, live, kept.1, kept.2.1⟩

#print axioms equal

end Libp2p.QClose.X86_64
