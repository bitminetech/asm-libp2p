import Proofs.AppStreamX86_64Public
import Proofs.AppStreamX86_64Footprint
import Proofs.AppStreamX86_64Schedule

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement] [inner : Stream.X86_64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

open VarintLength.X86_64 (ambient)

omit placement inner in
theorem preserves {s t : Cpu} (same : kept t = kept s) :
    (∀ r : GPR, Preserved r → t.regs.get r = s.regs.get r) ∧
      t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s := by
  simp only [kept, Prod.mk.injEq] at same
  obtain ⟨bx, bp, a, b, c, d, f, bits, env⟩ := same
  refine ⟨?_, bits, env⟩
  intro r keep
  cases r <;> simp [Preserved] at keep <;> assumption

theorem placed_equal : Discv5.Baseline.Equal placedRequirements := by
  constructor
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, r.value, r.mem, ?_⟩
    rw [r.mem, finalMemory, readSize_writeSize_q]
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, r.stack, r.ms, (preserves r.saved).1⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_, fun _ member _ _ _ hit => footprint e member hit⟩
    rw [r.mem]
    exact outside e
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.pc, noEarly e r.run, fun _ other => unique e other r.run⟩
  · intro base s extent g e slots size code allowed
    obtain ⟨t, r⟩ := serial e
    have run : Retires base (trace base s g) s t := r.run
    exact ⟨t, r.run, r.mem, run.schedule slots size
      (fun w mem => ⟨(code w mem).2, allowed w mem⟩)⟩
  · intro base s t extent g es et state arg out stack h record
    obtain ⟨u, r⟩ := serial es
    obtain ⟨v, q⟩ := serial et
    exact ⟨u, v, r.run, q.run, publicTrace es et state arg out stack h record⟩
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, r.value, r.mem, (preserves r.saved).2.2⟩
  · refine ⟨rfl, Stream.X86_64.equal.timing.1, Slot.X86_64.equal.timing.1, ?_⟩
    intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    refine ⟨t, r.run, ?_⟩
    by_cases a : live s g = 0 <;>
      by_cases b : wordAt s (live s g + kindField) = applicationKind <;>
      by_cases c : reported (wordAt s (live s g + flagsField)) = true <;>
      simp [trace, prefixTrace, suffixTrace, suffixPath, a, b, c] <;> omega
  · intro base s extent g e
    obtain ⟨t, r⟩ := serial e
    exact ⟨t, r.run, (preserves r.saved).2⟩

omit placement inner in
theorem placement_equal : PlacementClaim := fun p q => @placed_equal p q

omit placement inner in
theorem equal : Discv5.Baseline.Equal requirements := placement_equal fixedPlacement fixedStream

end Libp2p.AppStream.X86_64
