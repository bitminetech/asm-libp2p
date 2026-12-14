import Reference.ShellMove
import Requirements.CopyRISCV64Equal

namespace Libp2p.ShellMove.RISCV64

open Libp2p.Copy.RISCV64

/-- Compaction moves exactly the unsent suffix, including overlapping source and destination. -/
def MoveClaim : Prop :=
  ∀ p base arg src dst target inputs s used sent, Entry p base arg src dst target inputs s →
    (readCopyJob p s arg).toJob = job used sent → sent ≤ used →
    ∃ t, Serial base arg src dst target p s t ∧ Status t 0 ∧
      memoryView p t = (reference (memoryView p s) dst.toNat used sent)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.RISCV64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMove.RISCV64
