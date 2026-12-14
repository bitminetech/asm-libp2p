import Proofs.OnSentRISCV64Schedule
import Proofs.OnSentRISCV64Footprint
import Proofs.OnSentRISCV64Public

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

open VarintLength.RISCV64 (applyPeerWrites_regs mappedBytes_peers)

theorem equal : Equal requirements := by
  constructor
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.value, ready.written, ready.word⟩
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.pc, ready.link, ready.stack, ready.stable.registers⟩
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.written, ready.stable.ordinary, fun _ mem _ _ h => footprint entry mem h⟩
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.pc, fun _ other => Retires.unique other run.serial⟩
  · intro c p s entry slots size safe
    obtain ⟨t, run, ready⟩ := traced_execution entry
    refine ⟨t, run.serial, run.schedule slots size safe, ?_, ?_, ?_⟩
    · simpa only [applyPeerWrites_regs] using ready.pc
    · simpa only [applyPeerWrites_regs] using ready.value
    · intro change found
      obtain ⟨_, _, _, _, fits⟩ := update_slot (input := c.request p s) (words := c.wordsAt p s)
        found entry.geometry
      have span := stateWordSpan (offset := change.address) entry.stateValid fits
      exact (mappedBytes_peers p t _ 8 slots.flatten (fun w hw i hi =>
        (safe w hw).2 c.state (by simp [Call.regions]) _ (span i hi))).trans (ready.word change found)
  · intro c p q s t left right pub
    obtain ⟨u, a, _⟩ := traced_execution left
    obtain ⟨v, b, _⟩ := traced_execution right
    exact ⟨u,v,a.serial,b.serial,publicTrace left pub⟩
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.value, ready.stable, ready.written, ready.word⟩
  · refine ⟨rfl, Conn.RISCV64.equal.timing.1, Slot.RISCV64.equal.timing.1, ?_⟩
    intro c p s entry
    obtain ⟨t, run, _⟩ := traced_execution entry
    exact ⟨t, run.serial, timing c p s⟩
  · intro c p s entry
    obtain ⟨t, run, ready⟩ := traced_execution entry
    exact ⟨t, run.serial, ready.stable.tags, ready.stable.effects, ready.stable.cycles, ready.stable.choices⟩

end Libp2p.OnSent.RISCV64
