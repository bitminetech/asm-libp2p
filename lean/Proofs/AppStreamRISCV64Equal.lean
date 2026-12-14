import Proofs.AppStreamRISCV64Execution
import Proofs.AppStreamRISCV64Properties

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open VarintLength.RISCV64 (mappedBytes_peers)

theorem placed_equal : Equal placedRequirements := by
  constructor
  · intro c p s entry
    obtain ⟨final, run, _, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, output, frame⟩
  · intro c p s entry
    obtain ⟨final, run, stable, pc, link, stack, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, pc, link, stack, stable.registers⟩
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, frame, stable.ordinary, fun _ member _ _ data => authorized entry member data⟩
  · intro c p s entry
    obtain ⟨final, run, _, pc, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, pc, fun _ other => other.unique run.serial⟩
  · intro c p s entry slots size safe
    obtain ⟨final, run, _, pc, _, _, zero, output, _⟩ := traced_execution entry
    refine ⟨final, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
    · simpa only [applyPeerWrites_regs] using pc
    · simpa only [applyPeerWrites_regs] using zero
    · exact (mappedBytes_peers p final c.output 8 slots.flatten (fun w hw i hi =>
        (safe w hw).2 c.out (by simp [Call.loans]) _ (outSpan entry.1.outValid i hi))).trans output
  · intro c p q s t left right handle header
    obtain ⟨a, ran, _⟩ := traced_execution left
    obtain ⟨b, other, _⟩ := traced_execution right
    refine ⟨a, b, ran.serial, other.serial, ?_⟩
    exact publicTrace left.1 handle header
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, zero, output, frame⟩ := traced_execution entry
    exact ⟨final, run.serial, zero, stable, output, frame⟩
  · refine ⟨rfl, Stream.RISCV64.equal.timing.1, Slot.RISCV64.equal.timing.1, ?_⟩
    intro c p s entry
    obtain ⟨final, run, _⟩ := traced_execution entry
    refine ⟨final, run.serial, ?_⟩
    by_cases a : c.live p s = 0 <;>
      by_cases k : c.wordAt p s (c.live p s + kindField) = applicationKind <;>
      by_cases f : reported (c.wordAt p s (c.live p s + flagsField)) = true <;>
      simp [trace, prefixPath, suffixPath, a, k, f] <;> omega
  · intro c p s entry
    obtain ⟨final, run, stable, _, _, _, _, _, _⟩ := traced_execution entry
    exact ⟨final, run.serial, stable.tags, stable.effects, stable.cycles, stable.choices⟩

omit placement inner in
theorem placement_equal : PlacementClaim := fun p q => @placed_equal p q

omit placement inner in
theorem equal : Discv5.Baseline.Equal requirements := placement_equal fixedPlacement fixedStream

end Libp2p.AppStream.RISCV64
