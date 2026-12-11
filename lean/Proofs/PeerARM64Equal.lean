import Proofs.PeerARM64Properties
import Requirements.PeerARM64Equal

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader (Span)
open VarintLength.ARM64 (ambient applyStateWrites)

variable [placement : Placement]

set_option maxRecDepth 12000 in
theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g entry
    obtain ⟨run, mem, _, _, status, _, _⟩ := serial entry
    exact ⟨finalState base s g, run, status, mem, mem.symm ▸ final_read s g⟩
  · intro base s extent g entry
    obtain ⟨run, _, pc, sp, _, _, _⟩ := serial entry
    have same := congrArg State.status (effectsExact entry).2
    have ambientStatus (t : State) : (ambient t).status = t.status := rfl
    have status : (finalState base s g).status = s.status := by
      simpa only [ambientStatus] using same
    exact ⟨finalState base s g, run, pc, sp, status, abiExact entry⟩
  · intro base s extent g entry
    obtain ⟨run, mem, _, _, _, _, _⟩ := serial entry
    refine ⟨finalState base s g, run, ?_, ?_, fun _ inTrace _ _ _ seen => footprint entry inTrace seen⟩
    · intro a stack out
      rw [mem]
      exact final_outside s g a stack out
    · intro a
      rw [mem]
      exact final_perm s g a
  · intro base s extent g entry
    obtain ⟨run, _, pc, _, _, _, _⟩ := serial entry
    refine ⟨finalState base s g, run, pc, ?_, fun _ other => deterministic entry.codeSeparate other run⟩
    intro event member same
    rcases retire_pc run member with wrapper | callee
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2 (same ▸ callee)
  · intro base s extent g entry slots size permitted apart
    obtain ⟨run, mem, _, _, _, _, _⟩ := serial entry
    exact ⟨finalState base s g, run, mem, run.schedule slots size apart⟩
  · intro base s t extent g es et state arg out stack word record
    exact ⟨finalState base s g, finalState base t g, (serial es).1, (serial et).1,
      public_trace base s t g es.valid state arg out stack word record⟩
  · intro base s extent g entry
    obtain ⟨run, mem, _, _, status, _, _⟩ := serial entry
    exact ⟨finalState base s g, run, status, mem, (effectsExact entry).2⟩
  · refine ⟨?_, Slot.ARM64.equal.timing.1, ?_⟩
    · rfl
    · intro base s extent g entry
      refine ⟨finalState base s g, (serial entry).1, ?_⟩
      by_cases raw : rawResult s g = 0#64 <;>
        by_cases h : Slot.low32 (handle s) < Slot.countWord (slotTable g) <;>
        by_cases m : Slot.low32 (headerAt s (Slot.offsetWord (slotTable g) (handle s))) =
          Slot.high32 (handle s) <;>
        by_cases l : Slot.high32 (headerAt s (Slot.offsetWord (slotTable g) (handle s))) = 0#64 <;>
        simp [fullTrace, setupTrace, leafTrace, leafPath, returnTrace, Slot.ARM64.beforeRange,
          Slot.ARM64.inRange, Slot.ARM64.generationMatches, Slot.ARM64.epilogue, raw, h, m, l]
  · intro base s extent g entry
    exact ⟨finalState base s g, (serial entry).1, effectsExact entry⟩

end Libp2p.Peer.ARM64
