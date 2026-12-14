import Proofs.OutDropRISCV64Footprint
import Proofs.OutDropRISCV64Data

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem equal : Equal requirements := by
  constructor
  · intro c p s e
    obtain ⟨t, events, path', trace, _, result, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, result, sequenceEq result⟩
  · intro c p s e
    obtain ⟨t, events, path', trace, abi, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, abi⟩
  · intro c p s e
    obtain ⟨t, events, path', trace, _, _, outside⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, path'.serial.footprint e, allowed e trace, outside⟩
  · intro c p s e
    obtain ⟨t, events, path', trace, abi, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, abi.1, path'.serial.away e,
      fun _ _ other => other.1.unique e path'.serial (other.2.length.trans trace.length.symm)⟩
  · intro c p s e slots size safe
    obtain ⟨t, events, path', trace, _, result, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, result, path'.schedule slots (by rw [trace.length, size]) safe⟩
  · intro c p s t e f
    obtain ⟨a, xs, left, trace, _⟩ := traced e
    obtain ⟨b, ys, right, trace', _⟩ := traced f
    exact ⟨a,b,xs,ys,⟨left.serial,trace⟩,⟨right.serial,trace'⟩,
      trace.1.trans trace'.1.symm, trace.2.trans trace'.2.symm⟩
  · intro c p s e
    obtain ⟨t, events, path', trace, abi, result, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, result, abi.2.2.2⟩
  · refine ⟨by decide +kernel, Copy.RISCV64.equal.timing.1, ?_⟩
    intro c p s e
    obtain ⟨t, events, path', trace, _⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, trace.length ▸ bound c⟩
  · intro c p s e
    obtain ⟨t, events, path', trace, abi, _, outside⟩ := traced e
    exact ⟨t, events, ⟨path'.serial, trace⟩, abi, outside⟩

#print axioms equal

end Libp2p.OutDrop.RISCV64
