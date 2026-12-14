import Reference.ShellMove
import Requirements.CopyX86_64Equal

namespace Libp2p.ShellMove.X86_64

open Libp2p.Copy.X86_64

/-- Compaction moves exactly the unsent suffix, including overlapping source and destination. -/
def MoveClaim : Prop :=
  ∀ base s used sent, Entry base s 0 used →
    (readJob s).toJob = job used sent → sent ≤ used →
    ∃ t, Serial base s t ∧ t.regs.rax = 0 ∧
      Shadow t.mem (reference (byteView s.mem) s.regs.rdx.toNat used sent)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.X86_64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMove.X86_64
