import Requirements.MplexEmitRISCV64Equal
namespace Libp2p.MplexEmit.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

theorem safeInstructions : sites.all (fun x => timingSafe x.scalar) = true := by decide +kernel

end Libp2p.MplexEmit.RISCV64
