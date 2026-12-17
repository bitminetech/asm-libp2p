import Requirements.SeenAddARM64Equal

namespace Libp2p.SeenAdd.ARM64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.SeenAdd.ARM64
