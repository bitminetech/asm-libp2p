import Reference.StreamFailed
import Requirements.ShellConnEventARM64Equal

namespace Libp2p.StreamFailed.ARM64

/-- Require the full record writer contract and its specialization to
    the action descriptor, including exact memory and failure semantics. -/
def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.ShellConnEvent.ARM64.requirements with
    reference := Libp2p.ShellConnEvent.ARM64.ReferenceClaim ∧ Refines }

end Libp2p.StreamFailed.ARM64
