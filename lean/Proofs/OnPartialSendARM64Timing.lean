import Requirements.OnPartialSendARM64Equal

namespace Libp2p.OnPartialSend.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.OnPartialSend.ARM64
