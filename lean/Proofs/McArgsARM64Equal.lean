import Requirements.McArgsARM64Equal
import Proofs.McArgsARM64Concurrency

namespace Libp2p.McArgs.ARM64
open Arm64

private theorem protected_regs (s : State) (i : BitVec 5) (status : i ≠ 0#5) (scratch : i ≠ 5#5) :
    (afterReturn s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [afterReturn, afterStatus, afterStrideOut, afterStride, afterEntriesOut, afterEntries,
    afterSlotsOut, afterSlots, afterCount, afterIndexOut, afterIndex, State.readReg64, State.writeReg64,
    State.setPC, State.advancePC, State.setMem, RegFile.read, RegFile.write,
    status, scratch]

private theorem access_within {base : Address} {s : State} (entry : Entry base s)
    (event : Access) (seen : event ∈ callTrace base s)
    (access : DataAccess) (part : event.2 = some access) (j : Nat) (bound : j < access.size) :
    let a := access.address + BitVec.ofNat 64 j
    if access.writes then OutputByte s a else Span (s.readReg64 .x0) (stateBytes s) a := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  have fields := fieldsFit entry.layout
  have siteBound : site.val < 11 := site.isLt
  obtain ⟨i, hi⟩ := site
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [eventAt] at part
  all_goals subst access
  all_goals dsimp at bound ⊢
  · exact ⟨1408 + j, by unfold indexField at fields; omega, by
      simp only [indexAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rfl⟩
  · exact ⟨0, j, bound, rfl⟩
  · exact ⟨1400 + j, by unfold capacityField at fields; omega, by
      simp only [countAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rfl⟩
  · exact ⟨1, j, bound, rfl⟩
  · exact ⟨1392 + j, by unfold entriesField at fields; omega, by
      simp only [entriesAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rfl⟩
  · exact ⟨2, j, bound, rfl⟩
  · have stride := strideFits entry.layout
    exact ⟨1416 + j, by unfold strideField at stride; omega, by
      simp only [strideAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rfl⟩
  · exact ⟨3, j, bound, rfl⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, rfl⟩
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, rfl, rfl, rfl, rfl, protected_regs s⟩
  · intro base s entry
    refine ⟨afterReturn s, (first_return entry).2, output_frame s, ?_, access_within entry⟩
    intro a
    change (resultMemory s).perm a = s.mem.perm a
    simp only [resultMemory, storeOutput, Memory.write64, VarintLength.ARM64.write8_perm]
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, (first_return entry).1⟩
  · intro base s entry slots len valid
    have run := (first_return entry).2
    exact ⟨afterReturn s, run, rfl, fetched_schedule run slots len
      (fun w h => (valid w h).2.1) (fun w h => (valid w h).2.2)⟩
  · intro base s u se ue state out
    refine ⟨afterReturn s, afterReturn u, (first_return se).2, (first_return ue).2, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro site _
    simp only [eventAt, indexAddress, countAddress, entriesAddress, strideAddress, state, out]
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, rfl, rfl, rfl⟩
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, rfl⟩
  · intro base s entry
    exact ⟨afterReturn s, (first_return entry).2, rfl, rfl⟩

#print axioms equal

end Libp2p.McArgs.ARM64
