import Requirements.StreamFreeRISCV64Equal

namespace Libp2p.StreamFree.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.StreamFree.RISCV64
