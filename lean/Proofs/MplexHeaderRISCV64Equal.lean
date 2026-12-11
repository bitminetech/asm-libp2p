import Requirements.MplexHeaderRISCV64Equal

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine)
open Libp2p.VarintPut.RISCV64 (applyPeerWrites)

theorem refinement : ReferenceClaim := by
  refine ⟨wire_claim, ?_⟩
  intro p s base input out sp link e
  obtain ⟨u, trace, run, _, canonical, _, _, _, _, _, zero, first, second, _⟩ := traced_execution e
  subst trace
  exact ⟨u, run, zero, Output.ofRecords first second⟩

theorem observed_steps : TerminationClaim := by
  intro p s base input out sp link e
  obtain ⟨_, trace, canonical, bound, schedule⟩ := scheduled_execution e
  subst trace
  let slots : List (List Peer) := List.replicate (callTrace p s base input).length []
  have size : slots.length = (callTrace p s base input).length := by simp [slots]
  have empty : slots.flatten = [] := by simp [slots]
  obtain ⟨run, _, ret, _⟩ := schedule slots size (by simp [SafeWrites, empty])
  exact ⟨_, run, bound, ret⟩

theorem retires_schedule : ConcurrencyClaim := by
  intro p s base input out sp link e slots size safe
  obtain ⟨u, trace, canonical, _, schedule⟩ := scheduled_execution e
  subst trace
  obtain ⟨run, fixed, ret, ra, stack, zero, first, second, outside⟩ := schedule slots size safe
  exact ⟨applyPeerWrites u slots.flatten, run, fixed, ret, ra, stack, zero,
    Output.ofRecords first second, outside⟩

theorem placed_equal : Equal placedRequirements := by
  constructor
  · exact refinement
  · intro p s base input out sp link e
    obtain ⟨u, trace, run, _, canonical, _, stable, ret, ra, stack, _, _, _, _⟩ := traced_execution e
    subst trace
    exact ⟨u, run, ret, ra, stack, stable.registers⟩
  · intro p s base input out sp link e
    obtain ⟨u, trace, run, _, canonical, _, stable, _, _, _, _, _, _, outside⟩ := traced_execution e
    subst trace
    exact ⟨u, run, stable.ram, outside⟩
  · exact observed_steps
  · exact retires_schedule
  · intro p q s t base input out sp link es et key length
    obtain ⟨u, first, run, _, sameFirst, _, _⟩ := traced_execution es
    obtain ⟨v, second, other, _, sameSecond, _, _⟩ := traced_execution et
    subst first
    subst second
    exact ⟨u, v, run, other, by unfold callTrace; rw [key, length]⟩
  · intro p s base input out sp link e
    obtain ⟨u, trace, run, _, canonical, _, stable, _, _, _, zero, first, second, outside⟩ :=
      traced_execution e
    subst trace
    exact ⟨u, run, zero, Output.ofRecords first second, stable, outside⟩
  · exact ⟨rfl, by decide +kernel, observed_steps⟩
  · intro p s base input out sp link e
    obtain ⟨u, trace, run, _, canonical, _, stable, _⟩ := traced_execution e
    subst trace
    exact ⟨u, run, stable.tags, stable.effects, stable.cycles, stable.choices⟩

omit placement in
theorem placement_equal : PlacementClaim := fun p => @placed_equal p

omit placement in
theorem equal : Equal requirements := placement_equal fixedPlacement

end Libp2p.MplexHeader.RISCV64
