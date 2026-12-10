import Models.YamuxHeaderX86_64Trace
import Proofs.YamuxHeaderX86_64Concurrency

namespace Libp2p.YamuxHeader.X86_64
open X86

theorem instructions_timingAllowed : instructions.all timingAllowed = true := by
  decide +kernel

theorem fixed_retirement_count : instructions.length = 14 := by decide +kernel

end Libp2p.YamuxHeader.X86_64
