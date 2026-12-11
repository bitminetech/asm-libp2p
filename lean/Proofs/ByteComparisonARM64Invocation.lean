import Proofs.ByteComparisonARM64Unequal

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)

def invocationEvents (base : Address) (s : State) : List Event :=
  frameEvents base s ++ lengthEvents base s ++
    (if leftLength s = rightLength s then
      [(pcAt base 20, [])] ++ ByteEquality.ARM64.trace (callee base) (atLeaf base s)
    else boundsEvents base (ready base s) ++ mismatchEvents base s (outcome s).isSome) ++
    returnEvents base s

theorem invocation {base : Address} {s : State} (entry : Entry base s) :
    ∃ t, Run base (invocationEvents base s) s t ∧
      StepsUntil (program base) (fun v => v.pc = s.readReg64 .lr) s t ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s) := by
  have first : ∃ t, Run base (invocationEvents base s) s t ∧
      t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s) := by
    by_cases eq : leftLength s = rightLength s
    · obtain ⟨t, run, ret, live, sp, fp, lr, mem, status, _⟩ := equal_invocation entry eq
      exact ⟨t, by simpa only [invocationEvents, if_pos eq, List.append_assoc] using run,
        ret, live, sp, fp, lr, mem, status⟩
    · simpa only [invocationEvents, if_neg eq, List.append_assoc] using unequal_invocation entry eq
  obtain ⟨t, run, final⟩ := first
  exact ⟨t, run, run.steps_until entry.outside entry.outsideLeaf, final⟩

#print axioms invocation

end Libp2p.ByteComparison.ARM64
