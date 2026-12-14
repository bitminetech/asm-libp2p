import Requirements.ActionReserveRISCV64Equal
import Proofs.ShellEventRISCV64Equal

namespace Libp2p.ActionReserve.RISCV64

/-- The core and shell leaves share the same machine program and record
    semantics. The action artifact is bound independently at its own address. -/
theorem equal : Discv5.Baseline.Equal requirements :=
  Libp2p.ShellEvent.RISCV64.equal

end Libp2p.ActionReserve.RISCV64
