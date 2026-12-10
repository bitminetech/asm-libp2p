import Proofs.YamuxHeaderRISCV64ClosedCall

namespace Libp2p.YamuxHeader.RISCV64
open LeanRV64D

/-- Architectural timing allowlist for the scalar handlers in this call.
This classifies instructions; it does not establish a hardware latency model. -/
def timingAllowed : instruction → Bool
  | .LOAD _ | .STORE _ | .SHIFTIOP _ | .ITYPE _ | .JALR _ => true
  | _ => false

theorem instructions_timingAllowed : sites.all (fun site => timingAllowed site.scalar) = true := by
  decide +kernel

theorem fixed_retirement_count : sites.length = 25 := by decide +kernel

end Libp2p.YamuxHeader.RISCV64
