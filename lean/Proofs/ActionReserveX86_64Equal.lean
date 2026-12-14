import Requirements.ActionReserveX86_64Equal
import Proofs.ShellEventX86_64Equal

namespace Libp2p.ActionReserve.X86_64

/-- The core and shell leaves share the same machine program and record
    semantics. The action artifact is bound independently at its own address. -/
theorem equal : Discv5.Baseline.Equal requirements :=
  Libp2p.ShellEvent.X86_64.equal

end Libp2p.ActionReserve.X86_64
