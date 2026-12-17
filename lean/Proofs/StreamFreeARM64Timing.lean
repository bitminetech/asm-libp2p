import Requirements.StreamFreeARM64Equal

namespace Libp2p.StreamFree.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.StreamFree.ARM64
