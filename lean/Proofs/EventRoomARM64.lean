import Proofs.EventRoomARM64Serial
import Proofs.EventRoomARM64Finish
import Requirements.EventRoomARM64Equal

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option linter.unusedSimpArgs false

private structure Frame (s t : State) : Prop where
  sp : t.sp = s.sp
  status : t.status = s.status
  keep : ambient t = ambient s
  regs : ∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5, 6#5, 7#5] →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private theorem stepFrame {base : Addr} {s t : State} {observation : Access}
    (step : ObservedStep (program base) s t observation) : Frame s t := by
  cases step with
  | @exec inst running fetch leaf grant =>
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp [accessGranted, evalAddrMode, State.readReg, State.readReg64, RegFile.read, Reg.x0, Reg.x1, MemWidth.bytes, BitVec.add_zero] at grant <;>
      simp [Program.evalInst, execInstWithSvc, grant, State.readReg, State.readReg64,
        State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setMem, State.setPState,
        execAddSubImm, execAddSubShift, execCondSelect, execBitfield, execMoveWide,
        ambient, Frame, RegFile.read, RegFile.write, Bool.not_true, checkAddrSPAligned,
        evalAddrMode, checkRegSPAligned, AddrMode.baseReg, Reg.x0, Reg.x1, Reg.lr, MemWidth.bytes]
    all_goals try (split <;> skip)
    all_goals refine ⟨?_, ?_, ?_, ?_⟩
    all_goals try rfl
    all_goals
      intro i hi
      have h (j : BitVec 5) (member : j ∈ [0#5, 3#5, 4#5, 5#5, 6#5, 7#5]) : i ≠ j :=
        fun eq => hi (eq.symm ▸ member)
      simp [State.readReg64, State.readReg, RegFile.read, State.setPC, State.advancePC,
        h 0 (by decide), h 3 (by decide), h 4 (by decide),
        h 5 (by decide), h 6 (by decide), h 7 (by decide)]
      all_goals split <;> simp [h 0#5 (by decide), h 3#5 (by decide), h 4#5 (by decide),
        h 5#5 (by decide), h 6#5 (by decide), h 7#5 (by decide)]


private theorem retiresFrame {base : Addr} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) : Frame s t := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | next step _ ih =>
    have first := stepFrame step
    exact ⟨ih.sp.trans first.sp, ih.status.trans first.status, ih.keep.trans first.keep,
      fun i hi => (ih.regs i hi).trans (first.regs i hi)⟩

private theorem traceFinish (base : Addr) (s : State) :
    ((path (kind s)).dropLast.dropLast.dropLast).map (evt base s) ++
      [evt base s 34, evt base s 35, evt base s 36] = callTrace base s := by
  simp only [callTrace, path]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem executes (base : Addr) (s : State) (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.mem = referenceMemory s ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 3#5, 4#5, 5#5, 6#5, 7#5] →
        final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨output, run, snapshot, pc, value⟩ := serialToOutput entry
  have address : output.readReg64 .lr = s.readReg64 .lr := (retiresFrame run).regs 30 (by decide)
  have whole := run.append (finish entry snapshot pc address value)
  rw [traceFinish base s] at whole
  have keep := retiresFrame whole
  exact ⟨exitState s output, whole, rfl, rfl, rfl, keep.sp, keep.status, keep.keep, keep.regs⟩

end Libp2p.EventRoom.ARM64
