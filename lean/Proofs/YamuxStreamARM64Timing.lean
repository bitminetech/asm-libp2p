import Requirements.YamuxStreamARM64Equal

namespace Libp2p.YamuxStream.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.YamuxStream.ARM64
