import Proofs.StreamHandleX86_64Effects

namespace Libp2p.StreamHandle.X86_64

open X86

variable [placement : Placement]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent pick entry
    obtain ⟨run, _, _, _, status, mem⟩ := serial entry
    refine ⟨finalState s, run, status, mem, ?_⟩
    rw [mem]
    exact readSize_writeSize_q _ _ _
  · intro base s extent pick entry
    obtain ⟨run, pc, sp, running, _, _⟩ := serial entry
    exact ⟨finalState s, run, pc, sp, running, (callable_kept entry).2.2⟩
  · intro base s extent pick entry
    obtain ⟨run, _, _, _, _, mem⟩ := serial entry
    refine ⟨finalState s, run, ?_, fun e active write address n seen => footprint active seen⟩
    intro address privateStack output
    rw [mem]
    exact outside privateStack output
  · intro base s extent pick entry
    obtain ⟨run, pc, _, _, _, _⟩ := serial entry
    refine ⟨finalState s, run, pc, ?_, fun _ other => other.unique entry.codeSeparate run⟩
    intro event active same
    rcases run.location active with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s extent pick entry slots size allowed data
    obtain ⟨run, _, _, _, _, mem⟩ := serial entry
    exact ⟨finalState s, run, mem, run.schedule slots size fun w seen => ⟨(allowed w seen).2, data w seen⟩⟩
  · intro base s t extent pick es et state input output stack
    exact ⟨finalState s, finalState t, (serial es).1, (serial et).1,
      trace_public base s t pick state input output stack⟩
  · intro base s extent pick entry
    obtain ⟨run, _, _, _, status, mem⟩ := serial entry
    exact ⟨finalState s, run, status, mem, (callable_kept entry).2.1⟩
  · refine ⟨?_, Handle.X86_64.equal.timing.1, ?_⟩
    · rfl
    · intro base s extent pick entry
      exact ⟨finalState s, (serial entry).1, rfl⟩
  · intro base s extent pick entry
    have kept := callable_kept entry
    exact ⟨finalState s, (serial entry).1, kept.1, kept.2.1⟩

end Libp2p.StreamHandle.X86_64
