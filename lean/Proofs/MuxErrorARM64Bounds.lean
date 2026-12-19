import Proofs.MuxErrorARM64Public
import Requirements.MuxErrorARM64Equal

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel

theorem bounded {tr : Report} (run : Execution c s tr u) : Bounded c tr := by
  obtain ⟨_,_,_,l,_⟩ := run
  exact ⟨by simp [beginEvents,leadEvents,prepareEvents,closeCallEvents,restoreEvents], l.bound⟩


end Libp2p.MuxError.ARM64
