import Requirements.ShellPollEventsARM64Equal
import Proofs.ShellPollEventsARM64Concurrency

namespace Libp2p.ShellPollEvents.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState read64_after_write64 write8_perm StepsN)

private theorem trace_member {layout base s event}
    (member : event ∈ callTrace layout base s) :
    ∃ i : Fin 6, event =
      eventAt base (s.readReg64 .x0) (readAddress layout s) (s.readReg64 .x2) i.val := by
  obtain ⟨i, belongs, eq⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, eq.symm⟩
  simp [path] at belongs
  omega

private theorem accesses (layout : Layout) (base : BitVec 64) (s : State) (event)
    (member : event ∈ callTrace layout base s) (p : BitVec 64) (width : Nat) (known : event.2 = some (p, width)) :
    (p, width) ∈ [(s.readReg64 .x0, 8), (readAddress layout s, 2), (s.readReg64 .x2, 8)] := by
  obtain ⟨i, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known <;> simp_all

private theorem retains_permissions (layout : Layout) (s : State) (a : BitVec 64) :
    (referenceMemory layout s).perm a = s.mem.perm a := by
  simp only [referenceMemory, Memory.write64, write8_perm]

private def preserved (s t : State) : Prop :=
  ∀ i : BitVec 5, i ∉ [0#5, 1#5] → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private theorem frame_step {layout : Layout} {base : BitVec 64} {s t : State} {event}
    (step : ObservedStep layout (program layout base) s t event) : ambient t = ambient s ∧ preserved s t := by
  cases step with
  | @exec inst running fetched leaf grant =>
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [load_index _ _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
      refine ⟨rfl, ?_⟩
      intro i keep
      have diff : i ≠ 0#5 := fun eq => keep (by simp [eq])
      simp [Reg.x0, Ne.symm diff]
    · rw [advance_address]
      refine ⟨rfl, ?_⟩
      intro i keep
      have diff : i ≠ 1#5 := fun eq => keep (by simp [eq])
      simp [Reg.x1, Ne.symm diff]
    · rw [load_field _ _ _ grant]
      refine ⟨rfl, ?_⟩
      intro i keep
      have diff : i ≠ 0#5 := fun eq => keep (by simp [eq])
      simp [Reg.x0, Ne.symm diff]
    · rw [store_output _ _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
      exact ⟨rfl, fun _ _ => rfl⟩
    · rw [zero_status]
      refine ⟨rfl, ?_⟩
      intro i keep
      have diff : i ≠ 0#5 := fun eq => keep (by simp [eq])
      simp [Reg.x0, Ne.symm diff]
    · rw [return_pc]
      exact ⟨rfl, fun _ _ => rfl⟩

private theorem frame_run {layout : Layout} {base : BitVec 64} {s t : State} {events}
    (run : Retires layout (program layout base) events s t) : ambient t = ambient s ∧ preserved s t := by
  induction run with
  | done => exact ⟨rfl, fun _ _ => rfl⟩
  | next step tail ih =>
    have before := frame_step step
    exact ⟨ih.1.trans before.1, fun i keep => (ih.2 i keep).trans (before.2 i keep)⟩

private theorem write_frame (s : State) (writes : List (BitVec 64 × BitVec 8)) :
    let final := applyStateWrites s writes
    final.regs = s.regs ∧ final.pc = s.pc ∧ final.sp = s.sp ∧ final.status = s.status := by
  induction writes generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons w rest ih => exact ih (patchState s w.1 w.2)

private theorem write_cells (s : State) (writes : List (BitVec 64 × BitVec 8)) (address : BitVec 64)
    (separate : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun w member => separate w (List.mem_cons_of_mem _ member))]
    change (s.mem.write8 w.1 w.2).cells address = _
    simp [Memory.write8, separate w (List.mem_cons_self)]

private theorem memory_frame (layout : Layout) (base : BitVec 64) (s : State)
    (entry : Entry layout base s) (a : BitVec 64)
    (outside : ∀ i : Fin 8, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (finalState layout base s).mem.cells a = s.mem.cells a := by
  rw [(refinement layout base s entry).2.1]
  exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ outside

private theorem equal_layout (layout : Layout) : Discv5.Baseline.Equal (requirements layout) := by
  constructor
  · intro base s entry
    have proof := refinement layout base s entry
    refine ⟨finalState layout base s, observed_steps layout base s entry, proof.1, proof.2.1, ?_, ?_⟩
    · rw [proof.2.1, referenceMemory, read64_after_write64]
    · exact output_high_zero _
  · intro base s entry
    have proof := refinement layout base s entry
    have frames := frame_run (observed_steps layout base s entry)
    exact ⟨finalState layout base s, observed_steps layout base s entry, proof.2.2.1,
      proof.2.2.2.2, proof.2.2.2.1.trans entry.running.symm, frames.2⟩
  · intro base s entry
    refine ⟨finalState layout base s, observed_steps layout base s entry, memory_frame layout base s entry,
      ?_, address_exact entry.arrayBorrow.extent, address_even entry.arrayBorrow.extent, accesses layout base s⟩
    intro a
    rw [(refinement layout base s entry).2.1, retains_permissions]
  · intro base s entry
    have actual := actual_steps layout base s entry
    refine ⟨finalState layout base s, observed_steps layout base s entry, actual,
      (refinement layout base s entry).2.2.1, ?_, ?_⟩
    · intro other steps
      exact steps_deterministic layout base steps actual
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      exact (entry.returnOutside i).symm
  · intro base s entry slots size _ code input field out
    have proof := refinement layout base s entry
    have writesCode (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace layout base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      let byte : Fin 24 := ⟨4 * i.val + j.val, by omega⟩
      simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using code w member byte
    have writesData (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace layout base s) (p : BitVec 64) (n : Nat)
        (present : event.2 = some (p, n)) (j : Fin n) : p + BitVec.ofNat 64 j.val ≠ w.1 := by
      have access := accesses layout base s event observed p n present
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at access
      rcases access with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact input w member j
      · exact field w member j
      · exact out w member j
    have frame := write_frame (finalState layout base s) slots.flatten
    refine ⟨applyStateWrites (finalState layout base s) slots.flatten,
      retires_schedule (observed_steps layout base s entry) slots size writesCode writesData,
      ?_, frame.2.1.trans proof.2.2.1, frame.2.2.1.trans proof.2.2.2.2,
      frame.2.2.2.trans (proof.2.2.2.1.trans entry.running.symm), ?_⟩
    · change ((applyStateWrites (finalState layout base s) slots.flatten).regs.read 0) = _
      rw [frame.1]
      exact proof.1
    · intro j
      rw [write_cells _ _ _ (fun w member => out w member j), proof.2.1]
  · intro base s t es et input array out _ idx
    refine ⟨finalState layout base s, finalState layout base t,
      observed_steps layout base s es, observed_steps layout base t et, ?_⟩
    simp only [callTrace, readAddress, input, array, out, idx]
  · intro base s entry
    have proof := refinement layout base s entry
    have observed := observed_steps layout base s entry
    exact ⟨finalState layout base s, observed, proof.2.1, proof.1, (frame_run observed).1⟩
  · refine ⟨by cases layout <;> decide +kernel, ?_⟩
    intro base s entry
    exact ⟨finalState layout base s, observed_steps layout base s entry, actual_steps layout base s entry⟩
  · intro base s entry
    have observed := observed_steps layout base s entry
    have frame := (frame_run observed).1
    have sameTrace : (ambient (finalState layout base s)).trace = (ambient s).trace :=
      congrArg State.trace frame
    exact ⟨finalState layout base s, observed, sameTrace, frame⟩

theorem POSIX.equal : Discv5.Baseline.Equal POSIX.requirements := equal_layout .posix
theorem Windows.equal : Discv5.Baseline.Equal Windows.requirements := equal_layout .windows

end Libp2p.ShellPollEvents.ARM64
