import Proofs.YamuxHeaderX86_64Concurrency

namespace Libp2p.YamuxHeader.X86_64
open X86

/-- Architectural timing allowlist; physical latency remains a target assumption. -/
def timingAllowed (inst : Instr) : Bool :=
  match inst.op with
  | .mov _ _ _ | .rot _ _ _ _ | .bswap _ _ | .bin _ _ _ _ | .ret => true
  | _ => false

theorem instructions_timingAllowed : instructions.all timingAllowed = true := by
  decide +kernel

theorem fixed_retirement_count : instructions.length = 14 := by decide +kernel

end Libp2p.YamuxHeader.X86_64
