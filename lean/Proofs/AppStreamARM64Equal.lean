import Proofs.AppStreamARM64Properties
import Proofs.AppStreamARM64Concurrency
import Proofs.AppStreamARM64Public

namespace Libp2p.AppStream.ARM64

open Arm64
open VarintLength.ARM64 (read64_after_write64)

variable [placement : Placement] [inner : Stream.ARM64.Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 550000

theorem placed_equal : Discv5.Baseline.Equal placedRequirements := by
  constructor
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, r.value, r.mem, ?_⟩
    rw [r.mem, finalMemory, read64_after_write64]
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, r.stack, r.status, r.regs⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_, memoryPerm r, ?_⟩
    · intro a frame out
      rw [r.mem]
      exact memoryOutside a frame out
    · intro event member p n w access
      simp only [fullTrace, List.mem_append] at member
      rcases member with h | h | h
      · exact prefixFootprint h access
      · exact nestedFootprint e h access
      · exact tailFootprint e h access
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, neverReturnsEarly e r, fun _ other => unique e other r.run⟩
  · intro base s extent g e slots size _ allowed
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.mem, r.run.schedule slots size allowed⟩
  · intro base s t extent g es et state arg out stack h record
    obtain ⟨u, r⟩ := serial es
    obtain ⟨v, q⟩ := serial et
    exact ⟨u, v, r.run, q.run, publicTrace es et state arg out stack h record⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.value, r.mem, r.ambient⟩
  · refine ⟨rfl, Stream.ARM64.equal.timing.1, Slot.ARM64.equal.timing.1, ?_⟩
    intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_⟩
    by_cases a : live s g = 0 <;>
      by_cases b : wordAt s (live s g + kindField) = applicationKind <;>
      by_cases c : reported (wordAt s (live s g + flagsField)) = true <;>
      simp [fullTrace, prefixTrace, suffixTrace, suffixPath, a, b, c] <;> omega
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.trace, r.ambient⟩

omit placement inner in
theorem placement_equal : PlacementClaim := fun p q => @placed_equal p q

omit placement inner in
theorem equal : Discv5.Baseline.Equal requirements := placement_equal fixedPlacement fixedStream

end Libp2p.AppStream.ARM64
