import Requirements.StreamFreeX86_64Equal

namespace Libp2p.StreamFree.X86_64

theorem timing : instructions.all timingSafe = true := by decide +kernel

end Libp2p.StreamFree.X86_64
