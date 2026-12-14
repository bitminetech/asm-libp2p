import Reference.StreamFailed
import Requirements.ShellConnEventX86_64Equal

namespace Libp2p.StreamFailed.X86_64

/-- Require the full record writer contract and its specialization to
    the action descriptor, including exact memory and failure semantics. -/
def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.ShellConnEvent.X86_64.requirements with
    reference := Libp2p.ShellConnEvent.X86_64.ReferenceClaim ∧ Refines }

end Libp2p.StreamFailed.X86_64
