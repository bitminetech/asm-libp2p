import Requirements.MplexHeaderARM64Equal

namespace Libp2p.MplexHeader.ARM64

open Arm64 Discv5.Baseline

theorem refinement : ReferenceClaim := by
  intro base s e
  obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
  exact ⟨u, replay, r.status, Output.ofRecords r.first r.second⟩

theorem observed_steps : TerminationClaim := by
  intro base s e
  obtain ⟨u, replay, r, bound, _⟩ := public_execution base s e
  exact ⟨u, replay, bound, r.ret⟩

theorem retires_schedule : ConcurrencyClaim := by
  intro base s e slots size safe
  obtain ⟨u, run, zero, ret, stack, fp, link, kept, ambient, first, second, frame⟩ := scheduled_execution base s e slots size safe
  exact ⟨u, run, zero, ⟨ret, stack, fp, link, kept⟩, ambient, Output.ofRecords first second, frame⟩

theorem equal : Equal requirements := by
  constructor
  · exact refinement
  · intro base s e
    obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
    exact ⟨u, replay, ⟨r.ret, r.stack, r.framePointer, r.link, r.preserved⟩, r.ambient⟩
  · intro base s e
    obtain ⟨u, replay, r, _, footprint⟩ := public_execution base s e
    exact ⟨u, replay, r.frame, footprint⟩
  · exact observed_steps
  · exact retires_schedule
  · intro base s t es et input output stack key size
    obtain ⟨u, run, _, _, _⟩ := public_execution base s es
    obtain ⟨v, other, _, _, _⟩ := public_execution base t et
    exact ⟨u, v, run, other, public_trace_equal base s t input output stack key size⟩
  · intro base s e
    obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
    exact ⟨u, replay, r.status, Output.ofRecords r.first r.second, r.ambient, r.frame⟩
  · exact ⟨by decide +kernel, by decide +kernel, observed_steps⟩
  · intro base s e
    obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
    exact ⟨u, replay, r.ambient⟩

end Libp2p.MplexHeader.ARM64
