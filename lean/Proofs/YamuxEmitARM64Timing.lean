import Requirements.YamuxEmitARM64Equal
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.YamuxEmit.ARM64
