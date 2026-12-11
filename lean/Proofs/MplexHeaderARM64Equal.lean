import Requirements.MplexHeaderARM64Equal

namespace Libp2p.MplexHeader.ARM64

variable [placement : Placement]

open Arm64 Discv5.Baseline

theorem refinement : ReferenceClaim := by
  refine ⟨wire_claim, ?_⟩
  intro base s e
  obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
  exact ⟨u, replay, r.status, Output.ofRecords r.first r.second⟩

theorem observed_steps : TerminationClaim := by
  intro base s e
  obtain ⟨u, replay, r, bound, footprint⟩ := public_execution base s e
  refine ⟨u, replay, bound, r.ret, ?_⟩
  intro event member returnPC
  have bytes := (footprint event member).1 ⟨0, by decide⟩
  rw [show BitVec.ofNat 64 (0 : Nat) = 0#64 from rfl, BitVec.add_zero, returnPC] at bytes
  exact bytes.elim e.returnOutside.1 e.returnOutside.2

theorem retires_schedule : ConcurrencyClaim := by
  intro base s e slots size safe
  obtain ⟨u, run, zero, ret, stack, fp, link, kept, ambient, first, second, frame⟩ := scheduled_execution base s e slots size safe
  exact ⟨u, run, zero, ⟨ret, stack, fp, link, kept, (congrArg State.status ambient : (noStackAmbient u).status = (noStackAmbient s).status)⟩, ambient, Output.ofRecords first second, frame⟩

theorem placed_equal : Equal placedRequirements := by
  constructor
  · exact refinement
  · intro base s e
    obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
    exact ⟨u, replay, ⟨r.ret, r.stack, r.framePointer, r.link, r.preserved, (congrArg State.status r.ambient : (noStackAmbient u).status = (noStackAmbient s).status)⟩, r.ambient⟩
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
  · exact ⟨rfl, by decide +kernel, observed_steps⟩
  · intro base s e
    obtain ⟨u, replay, r, _, _⟩ := public_execution base s e
    exact ⟨u, replay, r.ambient⟩

omit placement in
theorem placement_equal : PlacementClaim := fun p => @placed_equal p

omit placement in
theorem equal : Equal requirements := placement_equal fixedPlacement

end Libp2p.MplexHeader.ARM64
