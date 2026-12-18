import Requirements.MplexEmitARM64Equal
namespace Libp2p.MplexEmit.ARM64

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem safeInstructions : instructions.all timingSafe = true := by decide +kernel

end Libp2p.MplexEmit.ARM64
