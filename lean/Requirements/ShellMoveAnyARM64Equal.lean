import Reference.ShellMoveAny
import Requirements.CopyARM64Equal

namespace Libp2p.ShellMoveAny.ARM64

open Libp2p.Copy.ARM64

/-- Append the disjoint SEND payload exactly after the occupied prefix. -/
def MoveClaim : Prop :=
  ∀ base s capacity used count, Entry base s count capacity →
    (readJob s).toJob = job capacity used count → used + count ≤ capacity →
    ∃ t, Serial base s t ∧ t.readReg64 .x0 = 0 ∧
      Shadow t.mem (reference (byteView s.mem) (s.readReg64 .x1).toNat (s.readReg64 .x2).toNat used count)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.ARM64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMoveAny.ARM64
