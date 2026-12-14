import Proofs.QCloseARM64Return
import Requirements.QCloseARM64Equal

namespace Libp2p.QClose.ARM64

open Arm64
open VarintLength.ARM64 (ambient)
open QEvent.ARM64 (x1 x2)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

private theorem completed_result (base : Addr) (s t : State) (q : Input) :
    (completed base s t q).readReg64 .x0 = t.readReg64 .x0 := by
  by_cases fit : q.fits <;>
    simp [completed, restored, afterHandle, fit, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, x2, x3, x4]

private theorem completed_status (base : Addr) (s t : State) (q : Input) :
    (completed base s t q).status = t.status := by
  by_cases fit : q.fits <;>
    simp [completed, restored, afterHandle, fit, State.setPC, State.setMem, State.writeReg64,
      RegFile.write, x2, x3, x4]

private theorem ready_regs (base : Addr) (s : State) (q : Input) (i : BitVec 5)
    (h1 : i ≠ 1#5) (h2 : i ≠ 2#5) (h3 : i ≠ 3#5) (h4 : i ≠ 4#5)
    (h29 : i ≠ 29#5) (h30 : i ≠ 30#5) :
    (ready base s q).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [ready, setupState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, x1, x2, x3, x4, h1, h2, h3, h4, h29, h30]

private theorem completed_regs (base : Addr) (s t : State) (q : Input) (i : BitVec 5)
    (h2 : i ≠ 2#5) (h3 : i ≠ 3#5) (h4 : i ≠ 4#5) (h29 : i ≠ 29#5) (h30 : i ≠ 30#5) :
    (completed base s t q).readReg64 (.gpr i) = t.readReg64 (.gpr i) := by
  by_cases fit : q.fits <;>
    simp [completed, restored, afterHandle, fit, State.setPC, State.setMem, State.writeReg64,
      State.readReg64, RegFile.read, RegFile.write, x2, x3, x4, h2, h3, h4, h29, h30]

private theorem ready_ambient (base : Addr) (s : State) (q : Input) :
    (ambient (ready base s q)).writeReg64 .sp s.sp = ambient s := rfl

private theorem completed_ambient (base : Addr) (s t : State) (q : Input) :
    ambient (completed base s t q) = (ambient t).writeReg64 .sp s.sp := by
  by_cases fit : q.fits <;>
    simp [completed, restored, afterHandle, fit, State.setPC, State.setMem, State.writeReg64,
      ambient, x2, x3, x4]

private theorem completed_trace (base : Addr) (s t : State) (q : Input) :
    (completed base s t q).trace = t.trace := by
  by_cases fit : q.fits <;>
    simp [completed, restored, afterHandle, fit, State.setPC, State.setMem, State.writeReg64, x2, x3, x4]

theorem execute {base : Addr} {s : State} {q : Input} (e : Entry base s q) :
    ∃ t, Run base s q t ∧ t.readReg64 .x0 = status q ∧ t.mem = finalMemory s q ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ t.trace = s.trace ∧ ambient t = ambient s := by
  obtain ⟨middle, nested, pc, sp, result, mem, live, kept, trace, air⟩ :=
    reserve_linked (entry_reservation e) (ready_state base s q) (ready_input base s q)
      (ready_offset base s q) (ready_link base s q)
  have frame : middle.sp = frame s := sp
  have statusEq : middle.status = s.status := live.trans (setup_status base s q 10)
  have after := finish_return e pc frame (statusEq.trans e.running) result mem
  let complete := completed base s middle q
  refine ⟨complete, append (append (prefix_run e) nested) after,
    (completed_result base s middle q).trans result, composed_memory e mem, rfl, rfl,
    (completed_status base s middle q).trans statusEq,
    ?_, (completed_trace base s middle q).trans trace, ?_⟩
  · intro i allowed
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at allowed
    by_cases isFP : i = 29#5
    · subst i
      rfl
    by_cases isLR : i = 30#5
    · subst i
      rfl
    have leafKeep : i ∉ [0#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] := by
      simp_all
    exact (completed_regs base s middle q i allowed.2.2.1 allowed.2.2.2.1 allowed.2.2.2.2.1
      isFP isLR).trans
      ((kept i leafKeep).trans
        (ready_regs base s q i allowed.2.1 allowed.2.2.1 allowed.2.2.2.1 allowed.2.2.2.2.1 isFP isLR))
  · exact (completed_ambient base s middle q).trans ((congrArg (fun state => state.writeReg64 .sp s.sp) air).trans (ready_ambient base s q))

#print axioms execute

end Libp2p.QClose.ARM64
