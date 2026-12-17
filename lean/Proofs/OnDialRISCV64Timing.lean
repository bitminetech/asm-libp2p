import Requirements.OnDialRISCV64Equal

namespace Libp2p.OnDial.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.OnDial.RISCV64
