import Requirements.ShellEntryARM64Equal
import Proofs.ShellEntryARM64Concurrency

namespace Libp2p.ShellEntry.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState accessGranted
  read64_after_write64 write8_perm StepsN)

private theorem trace_member {base : BitVec 64} {s : State} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin words.length, event =
      eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  unfold path at belongs
  split at belongs
  all_goals simp [List.mem_range] at belongs
  all_goals simp only [words, List.length_cons, List.length_nil]
  all_goals omega

private theorem accesses (base : BitVec 64) (s : State) (event) (member : event ∈ callTrace base s)
    (p : BitVec 64) (known : event.2 = some p) :
    p = s.readReg64 .x1 ∨ p = s.readReg64 .x0 + 8 ∨ p = s.readReg64 .x0 + 24 ∨
      p = s.readReg64 .x0 + 88 ∨ p = s.readReg64 .x2 := by
  obtain ⟨i, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known <;> simp_all

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  simp only [referenceMemory, Memory.write64, write8_perm]

private def preserved (s t : State) : Prop :=
  ∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5, 5#5] →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem frame_step {base : BitVec 64} {s t : State} {event}
    (step : ObservedStep (program base) s t event) : ambient t = ambient s ∧ preserved s t := by
  cases step with
  | @exec inst running fetched leaf grant =>
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [load_handle _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x1]
      intro h
      subst i
      simp at keep
    · rw [and_imm]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x1]
      intro h
      subst i
      simp at keep
    · rw [move]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x5]
      intro h
      subst i
      simp at keep
    · rw [load _ _ _ _ (show s.mem.canRead (s.readReg64 .x0 + 8) 8 = true from grant)]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x3]
      intro h
      subst i
      simp at keep
    · rw [cmp]
      exact ⟨rfl, fun _ _ => rfl⟩
    · change (let after := if s.pstate.c then s.setPC (s.pc + 16) else s.advancePC
        ambient after = ambient s ∧ preserved s after)
      split <;> exact ⟨rfl, fun _ _ => rfl⟩
    · rw [load _ _ _ _ (show s.mem.canRead (s.readReg64 .x0 + 88) 8 = true from grant)]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x3]
      intro h
      subst i
      simp at keep
    · rw [load _ _ _ _ (show s.mem.canRead (s.readReg64 .x0 + 24) 8 = true from grant)]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x4]
      intro h
      subst i
      simp at keep
    · rw [madd]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x5]
      intro h
      subst i
      simp at keep
    · have writable : s.mem.canWrite (s.readReg64 .x2) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x5 (.Offset .x2 0#64)) s) = _ ∧
        preserved s ((program base).evalInst (.str .X64 .x5 (.Offset .x2 0#64)) s)
      rw [store base s .x5 .x2 (by decide) writable]
      exact ⟨rfl, fun _ _ => rfl⟩
    · rw [move]
      refine ⟨rfl, ?_⟩
      intro i keep
      simp_all [Reg.x0]
      intro h
      subst i
      simp at keep
    · rw [ret]
      exact ⟨rfl, fun _ _ => rfl⟩

private theorem frame_run {base : BitVec 64} {s t : State} {events}
    (run : Retires (program base) events s t) : ambient t = ambient s ∧ preserved s t := by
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

private theorem memory_frame (base : BitVec 64) (s : State) (entry : Entry base s) (a : BitVec 64)
    (outside : ∀ i : Fin 8, a ≠ s.readReg64 .x2 + BitVec.ofNat 64 i.val) :
    (finalState base s).mem.cells a = s.mem.cells a := by
  rw [(refinement base s entry).2.1]
  exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ outside

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    have proof := refinement base s entry
    refine ⟨finalState base s, observed_steps base s entry, proof.1, proof.2.1, ?_⟩
    rw [proof.2.1, referenceMemory, read64_after_write64]
  · intro base s entry
    have proof := refinement base s entry
    have frames := frame_run (observed_steps base s entry)
    exact ⟨finalState base s, observed_steps base s entry, proof.2.2.1,
      proof.2.2.2.2, proof.2.2.2.1.trans entry.running.symm, frames.2⟩
  · intro base s entry
    refine ⟨finalState base s, observed_steps base s entry, memory_frame base s entry, ?_, accesses base s⟩
    intro a
    rw [(refinement base s entry).2.1, retains_permissions]
  · intro base s entry
    have actual : StepsN (program base) (callTrace base s).length s (finalState base s) := by
      simpa [callTrace] using actual_steps base s entry
    refine ⟨finalState base s, observed_steps base s entry, actual,
      by simpa [callTrace] using path_bounded s, (refinement base s entry).2.2.1, ?_, ?_⟩
    · intro other steps
      exact steps_deterministic base steps actual
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      exact (entry.returnOutside i).symm
  · intro base s entry slots size _ code context output input
    have proof := refinement base s entry
    have writesCode (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      let byte : Fin 48 := ⟨4 * i.val + j.val, by
        have limit : i.val < 12 := i.isLt
        omega⟩
      simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using code w member byte
    have writesData (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (p : BitVec 64) (present : event.2 = some p)
        (j : Fin 8) : p + BitVec.ofNat 64 j.val ≠ w.1 := by
      rcases accesses base s event observed p present with rfl | rfl | rfl | rfl | rfl
      · exact input w member j
      · exact context w member 8 (by decide) j
      · exact context w member 24 (by decide) j
      · exact context w member 88 (by decide) j
      · exact output w member j
    have frame := write_frame (finalState base s) slots.flatten
    refine ⟨applyStateWrites (finalState base s) slots.flatten,
      retires_schedule (observed_steps base s entry) slots size writesCode writesData,
      ?_, frame.2.1.trans proof.2.2.1, frame.2.2.1.trans proof.2.2.2.2,
      frame.2.2.2.trans (proof.2.2.2.1.trans entry.running.symm), ?_⟩
    · change ((applyStateWrites (finalState base s) slots.flatten).regs.read 0) = _
      rw [frame.1]
      exact proof.1
    · intro j
      rw [write_cells _ _ _ (fun w member => output w member j), proof.2.1]
  · intro base s t es et context input output _ cap idx
    refine ⟨finalState base s, finalState base t, observed_steps base s es, observed_steps base t et, ?_⟩
    unfold callTrace path
    rw [context, input, output, cap, idx]
  · intro base s entry
    have proof := refinement base s entry
    have observed := observed_steps base s entry
    exact ⟨finalState base s, observed, proof.2.1, proof.1, (frame_run observed).1⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    exact ⟨finalState base s, observed_steps base s entry,
      by simpa [callTrace] using actual_steps base s entry, by simpa [callTrace] using path_bounded s⟩
  · intro base s entry
    have observed := observed_steps base s entry
    have preserved := (frame_run observed).1
    have traceEq : (ambient (finalState base s)).trace = (ambient s).trace :=
      congrArg State.trace preserved
    exact ⟨finalState base s, observed, traceEq, preserved⟩

end Libp2p.ShellEntry.ARM64
