import Proofs.ShellLayoutARM64
import Requirements.ShellLayoutARM64Equal
import Proofs.ShellLayoutARM64Concurrency

namespace Libp2p.ShellLayout.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient applyStateWrites patchState accessGranted
  read64_after_write64 write8_perm StepsN)

private theorem trace_member {base : BitVec 64} {s : State} {event}
    (member : event ∈ callTrace base s) :
    ∃ i : Fin words.length, event = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) i.val := by
  obtain ⟨i, belongs, equal⟩ := List.mem_map.mp member
  refine ⟨⟨i, ?_⟩, equal.symm⟩
  unfold path at belongs
  split at belongs <;> (try split at belongs) <;> (try split at belongs) <;> (try split at belongs)
  all_goals simp [List.mem_range, List.mem_append] at belongs
  all_goals simp only [words, List.length_cons, List.length_nil]
  all_goals omega

private theorem accesses (base : BitVec 64) (s : State) (event) (member : event ∈ callTrace base s)
    (p : BitVec 64) (known : event.2 = some p) :
    p = s.readReg64 .x0 ∨ p = s.readReg64 .x0 + 8 ∨ Field (s.readReg64 .x1) p := by
  obtain ⟨i, rfl⟩ := trace_member member
  dsimp [eventAt] at known
  split at known <;> simp_all [Field]

private theorem retains_permissions (s : State) (a : BitVec 64) :
    (referenceMemory s).perm a = s.mem.perm a := by
  unfold referenceMemory
  cases reference (params s) with
  | invalidConfig => rfl
  | ok n => simp only [writeLayout, Memory.write64, write8_perm]

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
private theorem ambient_step {base : BitVec 64} {s t : State} {event}
    (step : ObservedStep (program base) s t event) : ambient t = ambient s := by
  cases step with
  | @exec inst running fetched leaf grant =>
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try rfl
    · rw [load _ _ _ _ (show s.mem.canRead (s.readReg64 .x0 + 0) 8 = true from grant)]
      rfl
    · rw [load _ _ _ _ (show s.mem.canRead (s.readReg64 .x0 + 8) 8 = true from grant)]
      rfl
    · rw [branch_zero]
      split <;> rfl
    · change ambient (if s.pstate.c && !s.pstate.z then _ else _) = _
      split <;> rfl
    · change ambient (if !s.pstate.c then _ else _) = _
      split <;> rfl
    · change ambient (if s.pstate.c && !s.pstate.z then _ else _) = _
      split <;> rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x7 (.Offset .x1 0#64)) s) = ambient s
      rw [store _ _ _ _ 0#64 (by decide) writable]
      rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 8#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x2 (.Offset .x1 8#64)) s) = ambient s
      rw [store _ _ _ _ 8#64 (by decide) writable]
      rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 16#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x3 (.Offset .x1 16#64)) s) = ambient s
      rw [store _ _ _ _ 16#64 (by decide) writable]
      rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 24#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x4 (.Offset .x1 24#64)) s) = ambient s
      rw [store _ _ _ _ 24#64 (by decide) writable]
      rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 32#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x5 (.Offset .x1 32#64)) s) = ambient s
      rw [store _ _ _ _ 32#64 (by decide) writable]
      rfl
    · have writable : s.mem.canWrite (s.readReg64 .x1 + 40#64) 8 = true := by
        simpa [accessGranted, evalAddrMode] using grant
      change ambient ((program base).evalInst (.str .X64 .x6 (.Offset .x1 40#64)) s) = ambient s
      rw [store _ _ _ _ 40#64 (by decide) writable]
      rfl

private theorem ambient_run {base : BitVec 64} {s t : State} {events}
    (run : Retires (program base) events s t) : ambient t = ambient s := by
  induction run with
  | done => rfl
  | next step tail ih => exact ih.trans (ambient_step step)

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

private theorem enough_room (s : State) (n : Nat)
    (success : reference (params s) = .ok n) : n < 2 ^ 64 ∧ n % 8 = 0 := by
  unfold reference at success
  split at success
  · simp at success
    rw [← success]
    exact ⟨contextBytes_fits _ (by assumption), contextBytes_aligned _ _⟩
  · cases success

private theorem read_first (m : Memory) (a v : BitVec 64) (d : Nat) (lo : 8 ≤ d) (hi : d ≤ 40) :
    (m.write64 (a + BitVec.ofNat 64 d) v).read64 a = m.read64 a := by
  apply VarintLength.ARM64.read64_write64_disjoint
  intro i j eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have e := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  simp only [BitVec.toNat_ofNat] at e
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    have proof := refinement base s entry
    refine ⟨finalState base s, observed_steps base s entry, proof.1, proof.2.1, ?_⟩
    have result := proof.2.1
    unfold referenceMemory at result
    cases answer : reference (params s) with
    | invalidConfig => simpa only [answer] using result
    | ok n =>
      have finite := enough_room s n answer
      refine ⟨finite.1, finite.2, ?_⟩
      simp only [answer] at result
      rw [result]
      dsimp only [writeLayout]
      rw [read_first _ _ _ 40 (by decide) (by decide)]
      rw [read_first _ _ _ 32 (by decide) (by decide)]
      rw [read_first _ _ _ 24 (by decide) (by decide)]
      rw [read_first _ _ _ 16 (by decide) (by decide)]
      rw [read_first _ _ _ 8 (by decide) (by decide)]
      exact read64_after_write64 _ _ _
  · intro base s entry
    have proof := refinement base s entry
    refine ⟨finalState base s, observed_steps base s entry, proof.2.2.1,
      (register_frame base s entry 1 (by decide)).1, proof.2.2.2, ?_⟩
    intro i keep
    exact (register_frame base s entry i keep).2
  · intro base s entry
    refine ⟨finalState base s, observed_steps base s entry, memory_frame base s entry, ?_, accesses base s⟩
    intro a
    rw [(refinement base s entry).2.1, retains_permissions]
  · intro base s entry
    have actual : StepsN (program base) (callTrace base s).length s (finalState base s) := by
      simpa [callTrace] using actual_steps base s entry
    refine ⟨finalState base s, observed_steps base s entry, actual,
      by simpa [callTrace] using path_bounded (params s), (refinement base s entry).2.2.1, ?_, ?_⟩
    · intro other steps
      exact steps_deterministic base steps actual
    · intro event member
      obtain ⟨i, rfl⟩ := trace_member member
      exact (entry.returnOutside i).symm
  · intro base s entry slots size _ code input output
    have proof := refinement base s entry
    have writesCode (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (j : Fin 4) :
        event.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
      obtain ⟨i, rfl⟩ := trace_member observed
      let byte : Fin 120 := ⟨4 * i.val + j.val, by
        have limit : i.val < 30 := i.isLt
        omega⟩
      simpa [eventAt, byte, BitVec.ofNat_add, BitVec.add_assoc] using code w member byte
    have writesData (w) (member : w ∈ slots.flatten) (event)
        (observed : event ∈ callTrace base s) (p : BitVec 64) (present : event.2 = some p)
        (j : Fin 8) : p + BitVec.ofNat 64 j.val ≠ w.1 := by
      rcases accesses base s event observed p present with rfl | rfl | field
      · exact input w member ⟨j.val, by omega⟩
      · have far := input w member ⟨8 + j.val, by omega⟩
        simpa [BitVec.ofNat_add, BitVec.add_assoc] using far
      · obtain ⟨l,eq⟩ := field_inside field j
        rw [eq]
        exact output w member l
    have frame := write_frame (finalState base s) slots.flatten
    refine ⟨applyStateWrites (finalState base s) slots.flatten,
      retires_schedule (observed_steps base s entry) slots size writesCode writesData,
      ?_, frame.2.1.trans proof.2.2.1, frame.2.2.1.trans (register_frame base s entry 1 (by decide)).1,
      frame.2.2.2.trans proof.2.2.2, ?_⟩
    · change ((applyStateWrites (finalState base s) slots.flatten).regs.read 0) = _
      rw [frame.1]
      exact proof.1
    · intro j
      rw [write_cells _ _ _ (fun w member => output w member j), proof.2.1]
  · intro base s t es et input output _ paramsEq
    refine ⟨finalState base s, finalState base t, observed_steps base s es, observed_steps base t et, ?_⟩
    unfold callTrace
    rw [input, output, paramsEq]
  · intro base s entry
    have proof := refinement base s entry
    have observed := observed_steps base s entry
    exact ⟨finalState base s, observed, proof.2.1, proof.1, ambient_run observed⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro base s entry
    exact ⟨finalState base s, observed_steps base s entry,
      by simpa [callTrace] using actual_steps base s entry, by simpa [callTrace] using path_bounded (params s)⟩
  · intro base s entry
    have observed := observed_steps base s entry
    have preserved := ambient_run observed
    have traceEq : (ambient (finalState base s)).trace = (ambient s).trace :=
      congrArg State.trace preserved
    exact ⟨finalState base s, observed, traceEq, preserved⟩

end Libp2p.ShellLayout.ARM64
