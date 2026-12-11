import Proofs.PeerX86_64Effects

namespace Libp2p.Peer.X86_64

open X86

variable [placement : Placement]

set_option linter.unusedSimpArgs false in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g entry
    obtain ⟨run, _, _, _, status, mem⟩ := serial entry
    refine ⟨finalState s g, run, status, mem, ?_⟩
    rw [mem]
    exact readSize_writeSize_q _ _ _
  · intro base s extent g entry
    obtain ⟨run, pc, sp, running, _, _⟩ := serial entry
    exact ⟨finalState s g, run, pc, sp, running, (callable_kept entry).2.2⟩
  · intro base s extent g entry
    obtain ⟨run, _, _, _, _, mem⟩ := serial entry
    refine ⟨finalState s g, run, ?_, fun e active write address n seen => footprint entry active seen⟩
    intro address privateStack output
    rw [mem]
    exact outside privateStack output
  · intro base s extent g entry
    obtain ⟨run, pc, _, _, _, _⟩ := serial entry
    refine ⟨finalState s g, run, pc, ?_, fun _ other => other.unique entry.codeSeparate run⟩
    intro event active same
    rcases run.location active with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s extent g entry slots size allowed data
    obtain ⟨run, _, _, _, _, mem⟩ := serial entry
    exact ⟨finalState s g, run, mem, run.schedule slots size fun w seen => ⟨(allowed w seen).2, data w seen⟩⟩
  · intro base s t extent g es et state input output stack handle header
    exact ⟨finalState s g, finalState t g, (serial es).1, (serial et).1,
      trace_public base s t g es.valid state input output stack handle header⟩
  · intro base s extent g entry
    obtain ⟨run, _, _, _, status, mem⟩ := serial entry
    exact ⟨finalState s g, run, status, mem, (callable_kept entry).2.1⟩
  · refine ⟨?_, Slot.X86_64.equal.timing.1, ?_⟩
    · rfl
    · intro base s extent g entry
      refine ⟨finalState s g, (serial entry).1, ?_⟩
      simp only [trace, List.length_append, setupTrace, List.length_map, List.length_range]
      have suffix : (returnTrace base s g).length = 8 + (if rawResult s g = 0#64 then 0 else 5) := by
        by_cases absent : rawResult s g = 0#64 <;> simp [returnTrace, absent]
      rw [suffix]
      change 12 + (Slot.X86_64.trace (leaf base) (traceState s) (slotTable g)).length + _ = _
      unfold Slot.X86_64.trace Slot.X86_64.path
      by_cases h : Slot.low32 (Slot.X86_64.handle (traceState s)) < Slot.countWord (slotTable g) <;>
        by_cases m : Slot.low32 (Slot.X86_64.header (traceState s) (slotTable g)) =
          Slot.high32 (Slot.X86_64.handle (traceState s)) <;>
        by_cases l : Slot.high32 (Slot.X86_64.header (traceState s) (slotTable g)) = 0#64 <;>
        simp [Slot.X86_64.beforeRange, Slot.X86_64.indexed, Slot.X86_64.matched,
          Slot.X86_64.epilogue, h, m, l] <;> omega
  · intro base s extent g entry
    have kept := callable_kept entry
    exact ⟨finalState s g, (serial entry).1, kept.1, kept.2.1⟩

end Libp2p.Peer.X86_64
