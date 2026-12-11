import Requirements.ListOutboundARM64Equal
import Proofs.ListOutboundARM64Concurrency

namespace Libp2p.ListOutbound.ARM64
open Arm64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base count extent s entry list table selected flag
    obtain ⟨_, run, mem, _, _, _⟩ := first_return entry
    refine ⟨afterReturn s, run, ?_⟩
    have h := congrArg (Option.map (s.mem.write64 (s.readReg64 x3))) (matches_reference selected flag)
    simpa only [Option.map_map, Function.comp_def, Option.map_some, mem, resultMemory] using h
  · intro base count extent s entry
    obtain ⟨_, run, _, sp, flags, status⟩ := first_return entry
    exact ⟨afterReturn s, run, rfl, sp, flags, status, registers_preserved s⟩
  · intro base count extent s entry
    obtain ⟨_, run, _, _, _, _⟩ := first_return entry
    exact ⟨afterReturn s, run, output_frame s, permissions_preserved s, trace_access_within entry⟩
  · intro base count extent s entry
    obtain ⟨stop, run, _, _, _, _⟩ := first_return entry
    exact ⟨afterReturn s, run, stop⟩
  · intro base count extent s entry slots len valid
    obtain ⟨_, run, mem, _, _, _⟩ := first_return entry
    exact ⟨afterReturn s, run, mem, fetched_schedule run slots len
      (fun w h => (valid w h).2.1) (fun w h => (valid w h).2.2)⟩
  · intro base count extent s u se ue index list table flags out
    obtain ⟨_, sr, _, _, _, _⟩ := first_return se
    obtain ⟨_, ur, _, _, _, _⟩ := first_return ue
    refine ⟨afterReturn s, afterReturn u, sr, ur, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro site _
    simp only [eventAt, index, list, table, flags, out]
  · intro base count extent s entry
    obtain ⟨_, run, mem, _, flags, status⟩ := first_return entry
    exact ⟨afterReturn s, run, mem, status, flags⟩
  · intro base count extent s entry
    exact ⟨afterReturn s, (first_return entry).2.1, rfl⟩
  · intro base count extent s entry
    exact ⟨afterReturn s, (first_return entry).2.1, effects_preserved s⟩

#print axioms equal

end Libp2p.ListOutbound.ARM64
