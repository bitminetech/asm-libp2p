import Requirements.OnPartialScoreARM64Equal

namespace Libp2p.OnPartialScore.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.OnPartialScore.ARM64
