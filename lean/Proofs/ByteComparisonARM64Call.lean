import Proofs.ByteComparisonARM64Result

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)
open MplexHeader (Disjoint)
open MplexHeader.ARM64.Memory (Agree)

def returnEvents (base : Address) (s : State) : List Event :=
  [(continuation base, [⟨frameBase s, 8, false⟩, ⟨frameBase s + 8#64, 8, false⟩]), (pcAt base 22, [])]

theorem output_agree (s : State) (r : Option Bool) {p : Address} {n : Nat}
    (separate : Disjoint p n (s.readReg64 .x3) 8) :
    Agree (outputMemory s r) (frameMemory s) p n := by
  have same : Agree (frameMemory s) (frameMemory s) p n := fun _ _ => rfl
  cases r with
  | none => exact same
  | some _ => exact same.write64 separate

theorem finish_call {base : Address} {s t : State} {r : Option Bool} (entry : Entry base s)
    (pc : t.pc = continuation base) (sp : t.sp = frameBase s) (live : t.status = s.status)
    (mem : t.mem = outputMemory s r) :
    Run base (returnEvents base s) t (returned t) ∧
      (returned t).pc = s.readReg64 .lr ∧ (returned t).status = s.status ∧
      (returned t).sp = s.sp ∧ (returned t).readReg64 .x29 = s.readReg64 .x29 ∧
      (returned t).readReg64 .lr = s.readReg64 .lr ∧
      (returned t).mem = outputMemory s r ∧
      (returned t).readReg64 .x0 = t.readReg64 .x0 := by
  have image : ImageLoaded base t.mem := by
    rw [mem]
    exact Agree.comparisonImage ((output_agree s r entry.outputApartImage).trans
      (frame_preserves entry.frameApartImage)) entry.image
  have away : Disjoint (frameBase s) 16 (s.readReg64 .x3) 8 :=
    fun a frame out => entry.frameApartOutput a out frame
  have agree := output_agree s r away
  have low := agree.subspan (offset := 0) (size := 8) (by decide)
  have high := agree.subspan (offset := 8) (size := 8) (by decide)
  simp only [BitVec.add_zero] at low
  have r0 : t.mem.canRead t.sp 8 = true := by
    rw [mem, sp, low.canRead]
    exact frame_reads _ _ entry.frameReads.1
  have r1 : t.mem.canRead (t.sp + 8#64) 8 = true := by
    rw [mem, sp, high.canRead]
    exact frame_reads _ _ entry.frameReads.2
  have w0 : t.mem.read64 (frameBase s) = s.readReg64 .x29 := by
    rw [mem, low.read64]
    exact (frame_words s).1
  have w1 : t.mem.read64 (frameBase s + 8#64) = s.readReg64 .lr := by
    rw [mem, high.read64]
    exact (frame_words s).2
  have aligned : t.spAligned = true := by
    apply (MplexHeader.ARM64.sp_alignment t).mpr
    rw [sp]
    exact frame_aligned s entry.leaf.stackAlign
  have run := exit_frame image pc (live.trans entry.leaf.live) aligned r0 r1
  rw [sp] at run
  refine ⟨run, ?_⟩
  rw [restore_words sp w0 w1]
  exact ⟨rfl, live, rfl, rfl, rfl, mem, rfl⟩

theorem equal_invocation {base : Address} {s : State} (entry : Entry base s)
    (matching : leftLength s = rightLength s) :
    ∃ t, Run base (frameEvents base s ++ lengthEvents base s ++ [(pcAt base 20, [])] ++
        Libp2p.ByteEquality.ARM64.trace (callee base) (atLeaf base s) ++ returnEvents base s) s t ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s) ∧
      ((Libp2p.ByteEquality.ARM64.descriptor s).toJob.Valid → Cleared t) := by
  obtain ⟨u, run, pc, live, memory, status, preserved, clear⟩ := run_equal_branch entry matching
  have sp : u.sp = frameBase s :=
    (congrArg State.sp preserved.1).trans (atLeaf_sp base s)
  have arg := atLeaf_arg base s (arg := .x3) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [Libp2p.ByteEquality.ARM64.resultMemory, equal_reference entry matching, atLeaf_mem, arg] at memory
  have mem : u.mem = outputMemory s (outcome s) := memory
  rw [Libp2p.ByteEquality.ARM64.expectedStatus, equal_reference entry matching] at status
  obtain ⟨last, ret, exitLive, exitSp, exitFP, exitLR, exitMem, exitStatus⟩ :=
    finish_call entry pc sp live mem
  refine ⟨returned u, run.trans last, ret, exitLive, exitSp, exitFP, exitLR, exitMem, exitStatus.trans status, fun valid => ?_⟩
  exact clear valid

end Libp2p.ByteComparison.ARM64
