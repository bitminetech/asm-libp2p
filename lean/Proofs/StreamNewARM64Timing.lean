import Requirements.StreamNewARM64Equal

namespace Libp2p.StreamNew.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.StreamNew.ARM64
