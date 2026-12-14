import Reference.ShellMove
import Requirements.CopyARM64Equal

namespace Libp2p.ShellMove.ARM64

open Libp2p.Copy.ARM64

/-- Compaction moves exactly the unsent suffix, including overlapping source and destination. -/
def MoveClaim : Prop :=
  ∀ base s used sent, Entry base s 0 used →
    (readJob s).toJob = job used sent → sent ≤ used →
    ∃ t, Serial base s t ∧ t.readReg64 .x0 = 0 ∧
      Shadow t.mem (reference (byteView s.mem) (s.readReg64 .x2).toNat used sent)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.ARM64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMove.ARM64
