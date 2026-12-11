import Proofs.StreamHandleARM64Properties
import Requirements.StreamHandleARM64Equal

namespace Libp2p.StreamHandle.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement]

set_option maxRecDepth 12000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent pick entry
    obtain ⟨run, mem, _, _, status, _, _⟩ := serial entry
    exact ⟨finalState base s, run, status, mem, mem.symm ▸ final_read s pick⟩
  · intro base s extent pick entry
    obtain ⟨run, _, pc, sp, _, _, _⟩ := serial entry
    have same := congrArg State.status (effectsExact entry).2
    have ambientStatus (t : State) : (ambient t).status = t.status := rfl
    have status : (finalState base s).status = s.status := by
      simpa only [ambientStatus] using same
    exact ⟨finalState base s, run, pc, sp, status, abiExact entry⟩
  · intro base s extent pick entry
    obtain ⟨run, mem, _, _, _, _, _⟩ := serial entry
    refine ⟨finalState base s, run, ?_, ?_, fun _ inTrace _ _ _ seen => footprint inTrace seen⟩
    · intro a stack out
      rw [mem]
      exact final_outside s pick a stack out
    · intro a
      rw [mem]
      exact final_perm s pick a
  · intro base s extent pick entry
    obtain ⟨run, _, pc, _, _, _, _⟩ := serial entry
    refine ⟨finalState base s, run, pc, ?_, fun _ other => deterministic entry.codeSeparate other run⟩
    intro event member same
    rcases retire_pc run member with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s extent pick entry slots size permitted apart
    obtain ⟨run, mem, _, _, _, _, _⟩ := serial entry
    exact ⟨finalState base s, run, mem, run.schedule slots size apart⟩
  · intro base s t extent pick es et state arg out stack
    exact ⟨finalState base s, finalState base t, (serial es).1, (serial et).1,
      public_trace base s t pick state arg out stack⟩
  · intro base s extent pick entry
    obtain ⟨run, mem, _, _, status, _, _⟩ := serial entry
    exact ⟨finalState base s, run, status, mem, (effectsExact entry).2⟩
  · refine ⟨?_, Handle.ARM64.equal.timing.1, ?_⟩
    · rfl
    · intro base s extent pick entry
      refine ⟨finalState base s, (serial entry).1, ?_⟩
      simp [fullTrace, setupTrace, leafTrace, returnTrace]
  · intro base s extent pick entry
    exact ⟨finalState base s, (serial entry).1, effectsExact entry⟩

end Libp2p.StreamHandle.ARM64
