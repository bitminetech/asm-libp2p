import Requirements.ActionReserveARM64Equal
import Proofs.ShellEventARM64Equal

namespace Libp2p.ActionReserve.ARM64

/-- The core and shell leaves share the same machine program and record
    semantics. The action artifact is bound independently at its own address. -/
theorem equal : Discv5.Baseline.Equal requirements :=
  Libp2p.ShellEvent.ARM64.equal

end Libp2p.ActionReserve.ARM64
