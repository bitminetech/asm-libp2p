import Proofs.OnSentARM64Properties

namespace Libp2p.OnSent.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s extent g entry
    obtain ⟨t, run, result, memory, _⟩ := serial entry
    exact ⟨t, run, result, memory⟩
  · intro base s extent g entry
    obtain ⟨t, run, _, _, pc, sp, effects, regs⟩ := serial entry
    exact ⟨t, run, pc, sp, (show (ambient t).status = (ambient s).status from congrArg State.status effects), regs⟩
  · intro base s extent g entry
    obtain ⟨t, run, _, mem, _⟩ := serial entry
    exact ⟨t, run, fun _ here _ _ _ access i => footprint entry here access i,
      fun p stack write => mem.symm ▸ final_outside (base := base) stack write,
      fun p => mem.symm ▸ final_perm (base := base) (s := s) (g := g) p⟩
  · intro base s extent g entry
    obtain ⟨t, run, _, _, pc, _⟩ := serial entry
    refine ⟨t, run, pc, ?_, fun _ other => other.deterministic entry.wrapperLookup entry.wrapperSlot
      entry.codeSeparate run⟩
    intro event here same
    rcases run.location here with wrapper | lookup | slot
    · exact entry.returnOutside.1 (same ▸ wrapper)
    · exact entry.returnOutside.2.1 (same ▸ lookup)
    · exact entry.returnOutside.2.2 (same ▸ slot)
  · intro base s extent g entry slots length _ allowed
    obtain ⟨t, run, _, mem, _⟩ := serial entry
    exact ⟨t, run, mem, run.schedule slots length allowed⟩
  · intro base s t extent g initial other view
    obtain ⟨sf, first, _⟩ := serial initial
    obtain ⟨tf, second, _⟩ := serial other
    exact ⟨sf, tf, first, second, trace_public initial other view⟩
  · intro base s extent g entry
    obtain ⟨t, run, result, mem, _, _, effect, _⟩ := serial entry
    exact ⟨t, run, result, mem, effect⟩
  · refine ⟨rfl, Conn.ARM64.equal.timing.1, Slot.ARM64.equal.timing.1, ?_⟩
    intro base s extent g entry
    obtain ⟨t, run, _⟩ := serial entry
    exact ⟨t, run, timing_exact entry⟩
  · intro base s extent g entry
    obtain ⟨t, run, _, _, _, _, effect, _⟩ := serial entry
    exact ⟨t, run, (show (ambient t).trace = (ambient s).trace from congrArg State.trace effect), effect⟩

end Libp2p.OnSent.ARM64
