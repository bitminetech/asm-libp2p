import Reference.ShellMoveAny
import Requirements.CopyRISCV64Equal

namespace Libp2p.ShellMoveAny.RISCV64

open Libp2p.Copy.RISCV64

/-- Append the disjoint SEND payload exactly after the occupied prefix. -/
def MoveClaim : Prop :=
  ∀ p base arg src dst target inputs s capacity used count, Entry p base arg src dst target inputs s →
    (readCopyJob p s arg).toJob = job capacity used count → used + count ≤ capacity →
    ∃ t, Serial base arg src dst target p s t ∧ Status t 0 ∧
      memoryView p t = (reference (memoryView p s) src.toNat dst.toNat used count)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.RISCV64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMoveAny.RISCV64
