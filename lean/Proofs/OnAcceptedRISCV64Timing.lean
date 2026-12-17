import Requirements.OnAcceptedRISCV64Equal

namespace Libp2p.OnAccepted.RISCV64

theorem timing : sites.all (fun s => timingSafe s.scalar) = true := by decide +kernel

end Libp2p.OnAccepted.RISCV64
