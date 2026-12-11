import Proofs.ByteComparisonARM64Invocation
import Proofs.ByteEqualityARM64Call

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address x5 descriptor)

structure SamePublic (s t : State) : Prop where
  job : descriptor s = descriptor t
  rightLength : rightLength s = rightLength t
  jobBase : s.readReg64 .x0 = t.readReg64 .x0
  leftBase : s.readReg64 .x1 = t.readReg64 .x1
  rightBase : s.readReg64 .x2 = t.readReg64 .x2
  outBase : s.readReg64 .x3 = t.readReg64 .x3
  stack : s.sp = t.sp

private theorem ready_descriptor {base : Address} {s : State} (entry : Entry base s) :
    descriptor (ready base s) = descriptor s := by
  have arg := ready_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide)
  have arg' := atLeaf_arg base s (arg := .x0) (by decide) (by decide) (by decide) (by decide) (by decide)
  calc
    descriptor (ready base s) = descriptor (atLeaf base s) := by
      simp only [descriptor, arg, arg', ready_mem, atLeaf_mem]
    _ = descriptor s := atLeaf_descriptor entry

private theorem bounds_public {base : Address} {a b : State}
    (arg : a.readReg64 .x0 = b.readReg64 .x0)
    (sides : ∀ side : BoundsSide, side.extent a = side.extent b ∧
      side.start a = side.start b ∧ side.length a = side.length b) :
    boundsEvents base a = boundsEvents base b ∧ (boundsValid a ↔ boundsValid b) := by
  have offset (side : BoundsSide) : side.badOffset a ↔ side.badOffset b := by
    unfold BoundsSide.badOffset
    rw [(sides side).1, (sides side).2.1]
  have len (side : BoundsSide) : side.badLength a ↔ side.badLength b := by
    unfold BoundsSide.badLength
    rw [(sides side).1, (sides side).2.1, (sides side).2.2]
  have events (side : BoundsSide) : side.events base a = side.events base b := by
    simp only [BoundsSide.events, arg, offset]
  have fails (side : BoundsSide) : side.fails a ↔ side.fails b := by
    simp only [BoundsSide.fails, offset, len]
  exact ⟨by simp only [boundsEvents, events, fails], by simp only [boundsValid, fails]⟩

set_option maxHeartbeats 350000 in
theorem invocation_public_trace {base : Address} {s t : State} (es : Entry base s) (et : Entry base t)
    (same : SamePublic s t) : invocationEvents base s = invocationEvents base t := by
  have lens : leftLength s = leftLength t := congrArg ByteEquality.ARM64.Descriptor.count same.job
  have eqCase : (leftLength s = rightLength s) ↔ (leftLength t = rightLength t) := by
    rw [lens, same.rightLength]
  have frame : frameBase s = frameBase t := by rw [frameBase, frameBase, same.stack]
  have readyJob : descriptor (ready base s) = descriptor (ready base t) :=
    (ready_descriptor es).trans (same.job.trans (ready_descriptor et).symm)
  have readyArgs : (ready base s).readReg64 .x0 = (ready base t).readReg64 .x0 := by
    rw [ready_arg base s (by decide) (by decide) (by decide) (by decide),
        ready_arg base t (by decide) (by decide) (by decide) (by decide), same.jobBase]
  have sides (side : BoundsSide) :
      side.extent (ready base s) = side.extent (ready base t) ∧
      side.start (ready base s) = side.start (ready base t) ∧
      side.length (ready base s) = side.length (ready base t) := by
    have sl := ready_value_regs es
    have tl := ready_value_regs et
    have geometry {a b : State} (j : descriptor a = descriptor b) (side : BoundsSide) :
        side.extent a = side.extent b ∧ side.start a = side.start b := by
      cases side
      · constructor
        · change a.mem.read64 (a.readReg64 .x0 + 0#64) = b.mem.read64 (b.readReg64 .x0 + 0#64)
          rw [BitVec.add_zero, BitVec.add_zero]
          exact congrArg ByteEquality.ARM64.Descriptor.leftExtent j
        · change a.mem.read64 (a.readReg64 .x0 + 0#64 + 8#64) = b.mem.read64 (b.readReg64 .x0 + 0#64 + 8#64)
          rw [BitVec.add_zero, BitVec.add_zero]
          exact congrArg ByteEquality.ARM64.Descriptor.leftOffset j
      · constructor
        · exact congrArg ByteEquality.ARM64.Descriptor.rightExtent j
        · simpa only [BoundsSide.start, BoundsSide.offset, BitVec.add_assoc] using
            congrArg ByteEquality.ARM64.Descriptor.rightOffset j
    have offsets := geometry readyJob side
    refine ⟨offsets.1, offsets.2, ?_⟩
    cases side
    · exact sl.1.trans (lens.trans tl.1.symm)
    · exact sl.2.trans (same.rightLength.trans tl.2.symm)
  obtain ⟨bounds, valid⟩ := bounds_public (base := base) readyArgs sides
  simp only [invocationEvents, frameEvents, lengthEvents, returnEvents, frame, same.jobBase]
  by_cases eq : leftLength s = rightLength s
  · have trace := ByteEquality.ARM64.publicTrace (callee base) (atLeaf base s) (atLeaf base t)
        (leaf_entry es) (leaf_entry et) ((atLeaf_descriptor es).trans (same.job.trans (atLeaf_descriptor et).symm))
        (by simpa only [atLeaf_arg _ _ (arg := .x0) (by decide) (by decide) (by decide) (by decide) (by decide)] using same.jobBase)
        (by simpa only [atLeaf_arg _ _ (arg := .x1) (by decide) (by decide) (by decide) (by decide) (by decide)] using same.leftBase)
        (by simpa only [atLeaf_arg _ _ (arg := .x2) (by decide) (by decide) (by decide) (by decide) (by decide)] using same.rightBase)
        (by simpa only [atLeaf_arg _ _ (arg := .x3) (by decide) (by decide) (by decide) (by decide) (by decide)] using same.outBase)
    simp only [if_pos eq, if_pos (eqCase.mp eq), trace]
  · have ne := fun e => eq (eqCase.mpr e)
    have output : outcome s = outcome t := by
      simp only [mismatch_reference es eq, mismatch_reference et ne, valid]
    simp only [if_neg eq, if_neg ne, bounds, output, mismatchEvents, same.outBase]

#print axioms invocation_public_trace

end Libp2p.ByteComparison.ARM64
