import Requirements.YamuxStreamRISCV64Equal

namespace Libp2p.YamuxStream.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.YamuxStream.RISCV64
