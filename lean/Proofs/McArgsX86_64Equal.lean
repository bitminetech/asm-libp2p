import Requirements.McArgsX86_64Equal
import Proofs.McArgsX86_64Concurrency

namespace Libp2p.McArgs.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside)

private theorem trace_access_within {base : Val} {s : Cpu} (entry : Entry base s)
    (event : Event) (seen : event ∈ callTrace base s)
    (access : Access) (data : access ∈ event.2) (i : Nat) (inside : i < access.2.2) :
    let a := access.2.1 + BitVec.ofNat 64 i
    if access.1 then OutputByte s a
    else Span s.regs.rdi (stateBytes s) a ∨ Span s.regs.rsp 8 a := by
  obtain ⟨site, member, rfl⟩ := List.mem_map.mp seen
  have bound := List.mem_range.mp member
  have choices : site = 0 ∨ site = 1 ∨ site = 2 ∨ site = 3 ∨ site = 4 ∨
      site = 5 ∨ site = 6 ∨ site = 7 ∨ site = 8 ∨ site = 9 ∨ site = 10 := by omega
  have fields := fieldsFit entry.layout
  unfold indexField capacityField entriesField at fields
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [eventAt, List.mem_singleton, List.not_mem_nil] at data
  all_goals subst access
  all_goals dsimp at inside ⊢
  · exact .inl ⟨1408 + i, by omega, by simp only [indexAddress, BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩
  · exact ⟨0, i, inside, rfl⟩
  · exact .inl ⟨1400 + i, by omega, by simp only [countAddress, BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩
  · exact ⟨1, i, inside, rfl⟩
  · exact .inl ⟨1392 + i, by omega, by simp only [entriesAddress, BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩
  · exact ⟨2, i, inside, rfl⟩
  · have stride := strideFits entry.layout
    unfold strideField at stride
    exact .inl ⟨1416 + i, by omega, by simp only [strideAddress, BitVec.ofNat_add, BitVec.add_assoc]; rfl⟩
  · exact ⟨3, i, inside, rfl⟩
  · exact .inr ⟨i, inside, rfl⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    exact ⟨t, run, mem⟩
  · intro base s entry
    obtain ⟨t, run, _, ret, sp, status, _, live⟩ := executes base s entry
    exact ⟨t, run, ret, sp, status, live, (kept_of_retires run).1⟩
  · intro base s entry
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    refine ⟨t, run, ?_, trace_access_within entry⟩
    intro a outside
    rw [mem, resultMemory, store_frame _ _ _ _ outside, store_frame _ _ _ _ outside,
      store_frame _ _ _ _ outside, store_frame _ _ _ _ outside]
  · intro base s entry
    obtain ⟨t, run, steps, ret, _, _, _, _⟩ := executes base s entry
    refine ⟨t, run, steps, ret, ?_⟩
    intro event member
    obtain ⟨site, inside, rfl⟩ := List.mem_map.mp member
    have bound : site < offsets.length := List.mem_range.mp inside
    change base + BitVec.ofNat 64 offsets[site]! ≠ ReturnWord s
    rw [getElem!_pos offsets site bound]
    exact (entry.returnOutside _ (List.getElem_mem bound)).symm
  · intro base s entry slots size valid
    obtain ⟨t, run, _, _, _, _, mem, _⟩ := executes base s entry
    obtain ⟨u, schedule, same⟩ := retires_schedule run slots size
      (fun w h => (valid w h).2.1) (fun w h => (valid w h).2.2)
    exact ⟨t, u, run, mem, schedule, same⟩
  · intro base s u se ue state out sp
    obtain ⟨t, run, _, _, _, _, _, _⟩ := executes base s se
    obtain ⟨v, replay, _, _, _, _, _, _⟩ := executes base u ue
    refine ⟨t, v, run, replay, ?_⟩
    unfold callTrace
    apply List.map_congr_left
    intro site _
    simp only [eventAt, indexAddress, countAddress, entriesAddress, strideAddress, state, out, sp]
  · intro base s entry
    obtain ⟨t, run, _, _, _, status, mem, _⟩ := executes base s entry
    exact ⟨t, run, mem, status, (kept_of_retires run).2.2.2⟩
  · intro base s entry
    obtain ⟨t, run, _, _⟩ := executes base s entry
    exact ⟨t, run, rfl⟩
  · intro base s entry
    obtain ⟨t, run, _, _, _, _, _, live⟩ := executes base s entry
    have kept := kept_of_retires run
    exact ⟨t, run, live, kept.2.1, kept.2.2.1⟩

#print axioms equal

end Libp2p.McArgs.X86_64
